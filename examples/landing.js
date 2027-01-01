(() => {
  'use strict';
  const art = document.getElementById('art');
  const toggle = document.getElementById('art-toggle');
  const ink = document.getElementById('ink');
  const controls = document.querySelectorAll('a, button, input');
  const reduced = matchMedia('(prefers-reduced-motion: reduce)');
  const ENTRANCE = 4.5;
  const WAVE = .8;
  const DOUBLE_PRESS = 500; // The usual double-click time, in ms.
  // Knot vertex index pairs inside the 32-number path: P0(0,1), A(6,7), B(12,13), C(18,19), D(24,25), P5(30,31).
  const KNOTS = [[6, 7], [12, 13], [18, 19], [24, 25]];

  // The markup holds the shape at rest: M x y followed by five cubic C c1x c1y c2x c2y x y segments.
  const paths = Array.from(art.querySelectorAll('#art-filaments path'));
  const shapes = paths.map(path => path.getAttribute('d').match(/-?[\d.]+/g).map(Number));
  const core = shapes[shapes.length >> 1];
  const strands = paths.map((path, i) => ({ path, rest: shapes[i], order: i / (paths.length - 1) }));

  // Coming back or reloading restores the page as it was left. A link to it starts afresh.
  const arrival = performance.getEntriesByType('navigation')[0]?.type;
  const left = arrival === 'reload' || arrival === 'back_forward' ? window.practiceState?.load() : null;
  if (left) {
    ink.value = left.ink;
    ink.dispatchEvent(new Event('input'));
    if (arrival === 'back_forward') controls[left.focus]?.focus({ preventScroll: true });
  }
  addEventListener('pagehide', () => window.practiceState?.save({
    ink: ink.value, paused, focus: Array.prototype.indexOf.call(controls, document.activeElement)
  }));

  const clamp = value => Math.min(1, Math.max(0, value));
  const smooth = t => t * t * (3 - 2 * t);
  const fmt = n => n.toFixed(1);

  function rotateAround(x, y, px, py, angle) {
    const dx = x - px;
    const dy = y - py;
    const c = Math.cos(angle);
    const s = Math.sin(angle);
    return [px + dx * c - dy * s, py + dx * s + dy * c];
  }

  function draw(progress, wave, time) {
    for (const { path, rest, order } of strands) {
      // Strands unfurl outward from the center folio leaf one after another.
      const spread = smooth(clamp(progress * 1.7 - order * .7));
      const v = rest.map((end, k) => core[k] + (end - core[k]) * spread);
      if (wave) {
        // Gentle breathing sway at outer margins while all four registration knots stay pinned.
        const sway0 = Math.sin(time * 1.05 + order * 2.4) + .4 * Math.sin(time * 1.7 + order * 3.9);
        const sway5 = Math.sin(time * 0.95 - order * 2.2 + 1.4) + .4 * Math.sin(time * 1.55 + order * 3.3);
        v[1] += wave * 6.5 * sway0;
        v[3] += wave * 12.5 * sway0;
        v[29] += wave * 10.5 * sway5;
        v[31] += wave * 5.5 * sway5;
        // Rotate each knot's incoming & outgoing handles by the same angle so curves stay G1-smooth.
        for (let j = 0; j < KNOTS.length; j++) {
          const [kx, ky] = KNOTS[j];
          const phase = time * 1.1 - j * .85 + order * 2.3;
          const angle = wave * .085 * (Math.sin(phase) + .4 * Math.sin(phase * 1.67 + order * 3.2));
          [v[kx - 2], v[ky - 2]] = rotateAround(v[kx - 2], v[ky - 2], v[kx], v[ky], angle);
          [v[kx + 2], v[ky + 2]] = rotateAround(v[kx + 2], v[ky + 2], v[kx], v[ky], angle);
        }
      }
      path.setAttribute(
        'd',
        `M${fmt(v[0])} ${fmt(v[1])}` +
        `C${fmt(v[2])} ${fmt(v[3])} ${fmt(v[4])} ${fmt(v[5])} ${fmt(v[6])} ${fmt(v[7])}` +
        `C${fmt(v[8])} ${fmt(v[9])} ${fmt(v[10])} ${fmt(v[11])} ${fmt(v[12])} ${fmt(v[13])}` +
        `C${fmt(v[14])} ${fmt(v[15])} ${fmt(v[16])} ${fmt(v[17])} ${fmt(v[18])} ${fmt(v[19])}` +
        `C${fmt(v[20])} ${fmt(v[21])} ${fmt(v[22])} ${fmt(v[23])} ${fmt(v[24])} ${fmt(v[25])}` +
        `C${fmt(v[26])} ${fmt(v[27])} ${fmt(v[28])} ${fmt(v[29])} ${fmt(v[30])} ${fmt(v[31])}`
      );
    }
  }

  let frame = 0;
  let time = 0;
  let last;
  let visible = false;
  let paused = left?.paused ?? false;
  // A drawing that already shows moves on from there. It doesn't fold up to open again.
  const open = paused || getComputedStyle(art.querySelector('.art-silk')).visibility === 'visible';

  function tick(now) {
    // A paused or hidden drawing resumes where it stopped.
    time += Math.min(50, now - last) / 1000;
    last = now;
    const progress = clamp(time / ENTRANCE);
    draw(open ? 1 : progress, WAVE * smooth(progress), time);
    frame = requestAnimationFrame(tick);
  }
  function update() {
    cancelAnimationFrame(frame);
    // A still drawing needs no button. If that one has the focus, the next control takes it.
    if (reduced.matches && document.activeElement === toggle) {
      document.querySelector('.landing-links a').focus({ preventScroll: true });
    }
    toggle.hidden = reduced.matches;
    toggle.title = paused ? 'Play motion' : 'Pause motion';
    toggle.setAttribute('aria-label', toggle.title);
    toggle.setAttribute('aria-pressed', String(paused));
    if (reduced.matches) {
      draw(1, 0, 0);
    } else if (visible && !paused) {
      last = performance.now();
      tick(last);
    }
  }

  // The drawing is its own pause control: motion that never ends needs one.
  let pressed = -Infinity;
  toggle.addEventListener('click', event => {
    // The rest of a double press must not undo the first.
    const again = event.timeStamp - pressed < DOUBLE_PRESS;
    pressed = event.timeStamp;
    if (again) return;
    paused = !paused;
    update();
  });
  reduced.addEventListener('change', update);
  new IntersectionObserver(entries => {
    visible = entries.at(-1).isIntersecting;
    update();
    art.classList.add('ready');
  }).observe(art);
})();
