// A few short, quiet sounds, synthesised with Web Audio: no audio file, so they work offline.
// Each sound is a handful of notes with a fast attack and an exponential decay.
// SOUNDS[name] = { len, queue, notes: [frequency, start, duration, volume, wave, glide to] }
const C5 = 523.25, D5 = 587.33, E5 = 659.25, Fs5 = 739.99, G5 = 783.99, A5 = 880, C6 = 1046.5, D6 = 1174.66, E6 = 1318.51, A6 = 1760;
export const SOUNDS = {
  click: { len: .04, notes: [[1500, 0, .035, .03, 'triangle', 900]] },                          // the clock stops: the answer is shown
  tick: { len: .06, notes: [[A5, 0, .06, .04]] },                                               // last seconds of a sprint
  timeup: { len: .55, queue: true, notes: [[G5, 0, .18, .055], [C5, .17, .38, .055]] },         // end of a sprint
  done: { len: .42, queue: true, notes: [[C5, 0, .16, .045], [G5, .12, .3, .045]] },            // end of a session
  great: { len: .75, queue: true, notes: [[C5, 0, .2, .045], [E5, .085, .2, .045], [G5, .17, .2, .045], [C6, .255, .5, .045]] },   // ... a very good one
  goal: { len: .8, queue: true, notes: [[D5, 0, .22, .045], [Fs5, .1, .22, .045], [A5, .2, .22, .045], [D6, .3, .5, .04]] },       // daily goal reached
  record: { len: .32, queue: true, notes: [[E6, 0, .1, .035], [A6, .08, .24, .035]] },          // a personal best
};

// Writes a sound into any audio context at time t0 (the tests render it offline).
export function schedule(ctx, name, t0) {
  for (const [f, at, dur, vol, type = 'sine', to] of SOUNDS[name].notes) {
    const o = ctx.createOscillator(), g = ctx.createGain(), t = t0 + at;
    o.type = type;
    o.frequency.setValueAtTime(f, t);
    if (to) o.frequency.exponentialRampToValueAtTime(to, t + dur);
    g.gain.setValueAtTime(0.0001, t);
    g.gain.exponentialRampToValueAtTime(vol, t + 0.008);
    g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    o.connect(g); g.connect(ctx.destination);
    o.start(t); o.stop(t + dur + 0.02);
  }
}

let ctx = null, busyUntil = 0;
function context() {
  if (!ctx) {
    const AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return null;
    // "ambient": mixed with the music of other apps instead of stopping it, and muted by the iPhone's silent switch
    try { if (navigator.audioSession) navigator.audioSession.type = 'ambient'; } catch { /* not supported */ }
    try { ctx = new AC({ latencyHint: 'interactive' }); } catch { return null; }
  }
  if (ctx.state !== 'running') ctx.resume?.().catch(() => {});
  return ctx;
}
// Browsers only let audio start inside a touch, a click or a key press: call this from those.
export function unlock() { context(); }
// Short sounds play at once; the longer ones wait for the previous one to end instead of covering it.
// Returns false when there is no audio here at all. A context that is still starting (the first
// gesture, or a return from the background) plays as soon as it runs, but never long after the event.
export function play(name) {
  const s = SOUNDS[name], c = s && context();
  if (!c) return false;
  const start = () => {
    const t = s.queue ? Math.max(c.currentTime + 0.01, busyUntil) : c.currentTime + 0.01;
    if (s.queue) busyUntil = t + s.len;
    schedule(c, name, t);
  };
  if (c.state === 'running') start();
  else { const t0 = performance.now(); c.resume?.().then(() => { if (performance.now() - t0 < 400) start(); }).catch(() => {}); }
  return true;
}
