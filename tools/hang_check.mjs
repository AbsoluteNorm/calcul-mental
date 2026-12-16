// Draws every family of the given chapters N times with a cap on the calls to Math.random per draw:
// a rejection loop that cannot end (or ends too rarely) shows up here instead of freezing the app.
// Usage: node tools/hang_check.mjs 33 34 [--n 3000] [--cap 200000]
const args = process.argv.slice(2), opt = k => { const i = args.indexOf(k); return i < 0 ? null : +args.splice(i, 2)[1]; };
const N = opt('--n') ?? 3000, CAP = opt('--cap') ?? 200000;
const orig = Math.random; let calls = 0, bad = 0;
Math.random = () => { if (++calls > CAP) throw new Error('cap'); return orig(); };
for (const c of args) {
  const { FAMILIES } = await import(`../js/parts/ch${c}.js`);
  for (const f of FAMILIES) {
    let worst = 0, hung = 0, t0 = Date.now();
    for (let i = 0; i < N; i++) { calls = 0; try { f.make(); } catch (e) { if (e.message !== 'cap') throw e; hung++; } worst = Math.max(worst, calls); }
    const ms = ((Date.now() - t0) / N).toFixed(2);
    if (hung || worst > CAP / 4) bad++;
    console.log(`${f.id.padEnd(7)} ${hung ? 'HANGS ' + hung + '/' + N : 'ok'}  worst ${worst} random calls, ${ms} ms per draw`);
  }
}
console.log(bad ? `${bad} families to look at` : 'OK: no rejection loop near the cap');
process.exit(bad ? 1 : 0);
