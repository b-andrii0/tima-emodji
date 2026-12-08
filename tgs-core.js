/* tgs-core.js — turns a picture into a Telegram .tgs (Lottie) emoji, fully in the browser.
 * Pipeline: RGBA pixels → clean alpha → ImageTracer (vector paths) → Lottie JSON → gzip.
 * Telegram limits for .tgs: 512×512 canvas, up to 60 FPS, up to 3 s, up to 64 KB.
 */
(function (root) {
  'use strict';
  const CANVAS = 512;
  const LIMIT = 64 * 1024;

  // From detailed to simple. The first preset that fits in 64 KB is used.
  const PRESETS = [
    { name: 'high',   numberofcolors: 24, pathomit: 6,  ltres: 1,   qtres: 1,   round: 1 },
    { name: 'high0',  numberofcolors: 24, pathomit: 6,  ltres: 1,   qtres: 1,   round: 0 },
    { name: 'mid',    numberofcolors: 16, pathomit: 10, ltres: 1.5, qtres: 1.5, round: 0 },
    { name: 'low',    numberofcolors: 12, pathomit: 16, ltres: 2,   qtres: 2,   round: 0 },
    { name: 'lower',  numberofcolors: 8,  pathomit: 24, ltres: 3,   qtres: 3,   round: 0 },
    { name: 'lowest', numberofcolors: 6,  pathomit: 32, ltres: 4,   qtres: 4,   round: 0 }
  ];

  // Semi-transparent edge pixels create thin "fringe" colour layers. Make alpha binary.
  function cleanAlpha(imgd) {
    const d = imgd.data;
    for (let i = 0; i < d.length; i += 4) {
      if (d[i + 3] < 128) { d[i] = d[i + 1] = d[i + 2] = 0; d[i + 3] = 0; } else d[i + 3] = 255;
    }
    return imgd;
  }

  // Palette from visible pixels only (k-means++ seeding with a fixed seed, so results repeat).
  // Small but bright details like a yellow rim get their own colour instead of being lost.
  function makePalette(imgd, k) {
    const d = imgd.data, px = [];
    const step = Math.max(1, Math.floor((imgd.width * imgd.height) / 40000));
    for (let i = 0; i < d.length; i += 4 * step) if (d[i + 3] === 255) px.push([d[i], d[i + 1], d[i + 2]]);
    if (!px.length) return [{ r: 0, g: 0, b: 0, a: 0 }];
    let seed = 12345; const rnd = () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
    const dist = (a, b) => (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2;
    const cent = [px[Math.floor(rnd() * px.length)]];
    const best = px.map(p => dist(p, cent[0]));
    while (cent.length < Math.min(k, px.length)) {
      let sum = 0; for (const b of best) sum += b; if (!sum) break;
      let t = rnd() * sum, idx = 0; while (t > best[idx] && idx < px.length - 1) { t -= best[idx]; idx++; }
      const c = px[idx]; cent.push(c);
      for (let j = 0; j < px.length; j++) best[j] = Math.min(best[j], dist(px[j], c));
    }
    for (let it = 0; it < 8; it++) {
      const acc = cent.map(() => [0, 0, 0, 0]);
      for (const p of px) { let bi = 0, bd = Infinity; for (let c = 0; c < cent.length; c++) { const dd = dist(p, cent[c]); if (dd < bd) { bd = dd; bi = c; } } const a = acc[bi]; a[0] += p[0]; a[1] += p[1]; a[2] += p[2]; a[3]++; }
      acc.forEach((a, c) => { if (a[3]) cent[c] = [a[0] / a[3], a[1] / a[3], a[2] / a[3]]; });
    }
    return [{ r: 0, g: 0, b: 0, a: 0 }].concat(cent.map(c => ({ r: Math.round(c[0]), g: Math.round(c[1]), b: Math.round(c[2]), a: 255 })));
  }

  const r = (v, dec) => { const m = Math.pow(10, dec); return Math.round(v * m) / m; };

  // One ImageTracer path (L and Q segments) → Lottie bezier {i, o, v, c}.
  function toBezier(path, scale, dec) {
    const segs = path.segments, v = [], ii = [], oo = [];
    const P = (x, y) => [r(x * scale, dec), r(y * scale, dec)];
    let sx = segs[0].x1, sy = segs[0].y1;
    v.push(P(sx, sy)); ii.push([0, 0]); oo.push([0, 0]);
    for (let k = 0; k < segs.length; k++) {
      const s = segs[k];
      const x0 = s.x1, y0 = s.y1;
      let ex, ey, out = [0, 0], inn = [0, 0];
      if (s.type === 'Q') {
        ex = s.x3; ey = s.y3;
        // quadratic → cubic: c1 = p0 + 2/3(q-p0), c2 = p1 + 2/3(q-p1); stored relative to vertices
        out = [r((2 / 3) * (s.x2 - x0) * scale, dec), r((2 / 3) * (s.y2 - y0) * scale, dec)];
        inn = [r((2 / 3) * (s.x2 - ex) * scale, dec), r((2 / 3) * (s.y2 - ey) * scale, dec)];
      } else { ex = s.x2; ey = s.y2; }
      oo[oo.length - 1] = out;
      if (k === segs.length - 1) { ii[0] = inn; } // closing segment returns to the start vertex
      else { v.push(P(ex, ey)); ii.push(inn); oo.push([0, 0]); }
    }
    return { i: ii, o: oo, v: v, c: true };
  }

  const sv = k => ({ a: 0, k: k });

  function buildLottie(td, dec) {
    const scale = CANVAS / td.width;
    const groups = [];
    td.layers.forEach((layer, li) => {
      const col = td.palette[li];
      if (!col || col.a < 128) return; // transparent colour = background
      const items = [];
      layer.forEach(path => {
        if (path.isholepath || path.segments.length < 2) return;
        items.push({ ty: 'sh', ks: sv(toBezier(path, scale, dec)) });
        path.holechildren.forEach(h => { const hp = layer[h]; if (hp && hp.segments.length >= 2) items.push({ ty: 'sh', ks: sv(toBezier(hp, scale, dec)) }); });
      });
      if (!items.length) return;
      const c = [r(col.r / 255, 3), r(col.g / 255, 3), r(col.b / 255, 3), 1];
      items.push({ ty: 'fl', c: sv(c), o: sv(100), r: 2 });
      // Hairline stroke in the same colour hides seams between neighbouring colour areas.
      items.push({ ty: 'st', c: sv(c), o: sv(100), w: sv(1), lc: 2, lj: 2 });
      items.push({ ty: 'tr', p: sv([0, 0]), a: sv([0, 0]), s: sv([100, 100]), r: sv(0), o: sv(100) });
      groups.push({ ty: 'gr', it: items, area: layer.length });
    });
    // Big colour areas go to the back (end of the list), small details on top.
    groups.sort((a, b) => a.area - b.area);
    groups.forEach(g => delete g.area);
    return {
      tgs: 1, v: '5.5.2', fr: 60, ip: 0, op: 60, w: CANVAS, h: CANVAS, nm: 'emoji', ddd: 0, assets: [],
      layers: [{
        ddd: 0, ind: 1, ty: 4, nm: 'art', sr: 1, ao: 0, ip: 0, op: 60, st: 0, bm: 0,
        ks: { o: sv(100), r: sv(0), p: sv([0, 0, 0]), a: sv([0, 0, 0]), s: sv([100, 100, 100]) },
        shapes: groups
      }]
    };
  }

  // Also produce an SVG of the same paths for the on-page preview.
  function buildSvg(td) {
    const s = CANVAS / td.width;
    let out = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${CANVAS} ${CANVAS}">`;
    td.layers.forEach((layer, li) => {
      const col = td.palette[li]; if (!col || col.a < 128) return;
      let d = '';
      const add = p => {
        const sg = p.segments; d += `M${sg[0].x1 * s} ${sg[0].y1 * s}`;
        sg.forEach(q => { d += q.type === 'Q' ? `Q${q.x2 * s} ${q.y2 * s} ${q.x3 * s} ${q.y3 * s}` : `L${q.x2 * s} ${q.y2 * s}`; });
        d += 'Z';
      };
      layer.forEach(p => { if (p.isholepath || p.segments.length < 2) return; add(p); p.holechildren.forEach(h => layer[h] && add(layer[h])); });
      if (d) { const c = `rgb(${col.r},${col.g},${col.b})`; out += `<path fill-rule="evenodd" fill="${c}" stroke="${c}" stroke-width="1" d="${d}"/>`; }
    });
    return out + '</svg>';
  }

  async function gzip(str, gzipFn) {
    if (gzipFn) return gzipFn(str);
    const cs = new CompressionStream('gzip');
    const stream = new Blob([str]).stream().pipeThrough(cs);
    return new Uint8Array(await new Response(stream).arrayBuffer());
  }

  // imgd: ImageData-like {width, height, data}. tracer: ImageTracer. Returns the best preset that fits.
  async function makeTgs(imgd, tracer, opts) {
    opts = opts || {};
    cleanAlpha(imgd);
    const start = Math.max(0, PRESETS.findIndex(p => p.name === (opts.start || 'high')));
    let last = null;
    for (let n = start; n < PRESETS.length; n++) {
      const p = PRESETS[n];
      const td = tracer.imagedataToTracedata(imgd, {
        pal: makePalette(imgd, p.numberofcolors), pathomit: p.pathomit, ltres: p.ltres, qtres: p.qtres,
        colorquantcycles: 1, rightangleenhance: false, blurradius: 0
      });
      const json = JSON.stringify(buildLottie(td, p.round));
      const bytes = await gzip(json, opts.gzip);
      last = { bytes, size: bytes.length, preset: p.name, svg: buildSvg(td), fits: bytes.length <= LIMIT };
      if (last.fits) return last;
      if (opts.onStep) opts.onStep(p.name, bytes.length);
    }
    return last; // simplest result; fits === false means the picture is too detailed
  }

  root.TGSCore = { makeTgs, buildLottie, buildSvg, LIMIT, PRESETS };
})(typeof window !== 'undefined' ? window : globalThis);
