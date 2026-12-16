// Chapter 38 — Probabilités : événements (finite universes; MPSI and ECG1, the three-event sieve formula is ECG only):
// complement, union and intersection, independent or incompatible events, two dice, repeated trials, simultaneous
// draws of two or three objects, loaded dice, three mutually independent events, sieve formula, random orders.
// No conditional probability (chapter 39), no random variable (chapters 40 to 42).
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where every
// probability is recomputed on an explicit universe (helpers c38_* of tools/chk/ch38.py): outcomes listed one by
// one, or regions of a diagram obtained by solving the linear system that the statement gives.
import { ri, pick, until } from '../gen.js';
import { binom, rsub, rcmp, rpy, dec, fr, fl, radd, rmul, sized } from './lib-proba.js';

const frac = (n, d) => `\\frac{${n}}{${d}}`;
// a chain of equal expressions ending with the value, consecutive duplicates removed: "$\frac{6}{36}=\frac{1}{6}$"
const eqs = (...parts) => `$${parts.filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
// k favourable cases out of n: the quotient as counted, then reduced
const ratio = (k, n) => [frac(k, n), fl(fr(k, n))];
const bin = (n, k) => (k === 1 ? String(n) : `\\binom{${n}}{${k}}`);
const list = L => (L.length < 2 ? L.join('') : `${L.slice(0, -1).join(', ')} et ${L[L.length - 1]}`);
const ONE = [1, 1];
// every member of the displayed chain of equalities must be equal to the probability found on the explicit universe
const chk = expr => ({ k: 'txt', f: `lambda ANS: c38_eq(ANS, tex, ${expr})` });
// uniform universe listed by Python, event given by a Python test on the outcome u
const uni = (universe, pred) => chk(`c38_prob(${universe}, lambda u: ${pred})`);
const NB = { 2: 'deux', 3: 'trois', 4: 'quatre', 5: 'cinq' };

// a population made of two kinds of objects, from which two or three are drawn together (38.G5, 38.G6)
const KINDS = [
  { intro: (a, b, p) => `Une urne contient $${a}$ boules rouges et $${b}$ boules vertes ; on en tire ${NB[p]} simultanément, au hasard.`, verb: 'de tirer',
    one: 'une boule rouge', many: 'boules rouges', each: 'une boule de chaque couleur', same: 'boules de la même couleur', mixed: 'des boules des deux couleurs', py: 'RV' },
  { intro: (a, b, p) => `On choisit au hasard ${NB[p]} personnes dans un groupe de $${a}$ filles et $${b}$ garçons.`, verb: 'de choisir',
    one: 'une fille', many: 'filles', each: 'une fille et un garçon', same: 'personnes du même sexe', mixed: 'au moins une fille et au moins un garçon', py: 'FG' },
  { intro: (a, b, p) => `Un lot contient $${a}$ pièces défectueuses et $${b}$ pièces conformes ; on en prélève ${NB[p]} au hasard, simultanément.`, verb: 'de prélever',
    one: 'une pièce défectueuse', many: 'pièces défectueuses', py: 'DC' },
  { intro: (a, b, p) => `D’un paquet de $${a}$ cartes rouges et $${b}$ cartes noires, on tire ${NB[p]} cartes simultanément, au hasard.`, verb: 'de tirer',
    one: 'une carte rouge', many: 'cartes rouges', each: 'une carte de chaque couleur', same: 'cartes de la même couleur', mixed: 'des cartes des deux couleurs', py: 'RN' },
];
// three first names; the first one starts with a consonant (it follows « que ») and is a girl’s name (agreement in a hint)
const TRIOS = [['Léa', 'Tom', 'Zoé'], ['Nina', 'Paul', 'Jade'], ['Sarah', 'Marc', 'Lina'], ['Chloé', 'Hugo', 'Rose']];

export const FAMILIES = [
  { id: '38.G1', c: 38, l: 1, t: 'Contraire, réunion, intersection', make() {
    // the four regions of the diagram in D-ths, all non-empty: A only, B only, both, neither
    const dm = ri(0, 4) < 3, D = dm ? pick([10, 20, 20]) : pick([6, 8, 12]);
    const [x, y, c, z] = until(() => { const x = ri(1, D - 3), y = ri(1, D - 3), c = ri(1, D - 3); return [x, y, c, D - x - y - c]; }, v => v[3] >= 1);
    const a = x + c, b = y + c, u = x + y + c, S = p => (dm ? dec([p, D]) : fl(fr(p, D))), par = e => (dm ? `(${e})` : `\\left(${e}\\right)`);
    const A = 'A', B = 'B', nA = '\\overline{A}', nB = '\\overline{B}', AB = 'A\\cap B', AuB = 'A\\cup B', AnB = 'A\\cap\\overline{B}', nn = '\\overline{A}\\cap\\overline{B}';
    const hu = '$P(A\\cup B)=P(A)+P(B)-P(A\\cap B)$';
    // [data of the statement, event asked, chain of the answer, hint, wording of the question when it is not a formula]
    const [giv, ask, chain, h, words] = [
      () => [[[A, a], [B, b], [AB, c]], AuB, [`${S(a)}+${S(b)}-${S(c)}`, S(u)], hu],
      () => [[[A, a], [B, b], [AuB, u]], AB, [`${S(a)}+${S(b)}-${S(u)}`, S(c)], `${hu}, à résoudre en $P(A\\cap B)$`],
      () => [[[A, a], [B, b], [AB, c]], nn, [`1-${par(`${S(a)}+${S(b)}-${S(c)}`)}`, S(z)], '$\\overline{A}\\cap\\overline{B}$ est le contraire de $A\\cup B$'],
      () => [[[A, a], [AB, c]], AnB, [`${S(a)}-${S(c)}`, S(x)], '$A$ est la réunion disjointe de $A\\cap B$ et de $A\\cap\\overline{B}$'],
      () => [[[A, a], [B, b], [AB, c]], '(A\\cap\\overline{B})\\cup(\\overline{A}\\cap B)', [`${S(a)}+${S(b)}-2\\times ${S(c)}`, S(x + y)],
        'dans $P(A)+P(B)$, l’intersection est comptée deux fois : la retirer deux fois', 'probabilité qu’un seul des deux événements $A$ et $B$ se réalise'],
      () => [[[A, a], [B, b], [AB, c]], '\\overline{A}\\cup\\overline{B}', [`1-${S(c)}`, S(D - c)], '$\\overline{A}\\cup\\overline{B}$ est le contraire de $A\\cap B$'],
      () => [[[A, a], [AB, c]], '\\overline{A}\\cup B', [`1-${par(`${S(a)}-${S(c)}`)}`, S(D - x)], '$\\overline{A}\\cup B$ est le contraire de $A\\cap\\overline{B}$, et $P(A\\cap\\overline{B})=P(A)-P(A\\cap B)$'],
      () => [[[A, a], [AB, c], [AuB, u]], B, [`${S(u)}-${S(a)}+${S(c)}`, S(b)], `${hu}, à résoudre en $P(B)$`],
      () => [[[A, a], [B, b], [nn, z]], AB, [`${S(a)}+${S(b)}-${par(`1-${S(z)}`)}`, S(c)], `$P(A\\cup B)=1-P(\\overline{A}\\cap\\overline{B})$, puis ${hu}`],
      () => [[[AuB, u], [AnB, x]], B, [`${S(u)}-${S(x)}`, S(b)], '$A\\cup B$ est la réunion disjointe de $B$ et de $A\\cap\\overline{B}$'],
      () => [[[nA, D - a], [nB, D - b], [AB, c]], AuB, [`${par(`1-${S(D - a)}`)}+${par(`1-${S(D - b)}`)}-${S(c)}`, S(u)], `revenir à $P(A)$ et $P(B)$ par le contraire, puis ${hu}`],
    ][pick([0, 0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8, 9, 10])]();
    return { q: `${list(giv.map(([e, p]) => `$P(${e})=${S(p)}$`))} : ${words || `$P(${ask})$`}`, a: eqs(...chain), h,
      chk: chk(`c38_space([${giv.map(([e, p]) => `(r'${e}',Rational(${p},${D}))`).join(',')}], r'${ask}')`) };
  } },

  { id: '38.G2', c: 38, l: 1, t: 'Événements indépendants ou incompatibles', make() {
    const dm = ri(0, 2) < 2, ind = ri(0, 18) < 13;
    const vals = dm ? [1, 2, 3, 4, 5, 6, 7, 8, 9].map(k => [k, 10]) : [[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5], [2, 5], [3, 5], [4, 5], [1, 6]];
    // incompatible events: P(A) + P(B) < 1, so that every region asked has a positive probability
    const [a, b] = until(() => [fr(...pick(vals)), fr(...pick(vals))], ([a, b]) => rcmp(a, b) !== 0 && (ind || rcmp(radd(a, b), ONE) < 0));
    const S = p => (dm ? dec(p) : fl(p)), na = rsub(ONE, a), nb = rsub(ONE, b), ab = rmul(a, b);
    const data = `$A$ et $B$ ${ind ? 'indépendants' : 'incompatibles'}, $P(A)=${S(a)}$`, both = `${data} et $P(B)=${S(b)}$`;
    const one = 'probabilité qu’un seul des deux événements se réalise';
    if (ind) {
      const t = pick([0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]), I = ask => chk(`c38_indep(${rpy(a)},${rpy(b)},r'${ask}')`);
      if (t === 0) return { q: `${both} : $P(A\\cap B)$`, a: eqs(`${S(a)}\\times ${S(b)}`, S(ab)), h: 'indépendants : $P(A\\cap B)=P(A)\\,P(B)$', chk: I('A\\cap B') };
      if (t === 1) return { q: `${both} : $P(A\\cup B)$`, a: eqs(`${S(a)}+${S(b)}-${S(a)}\\times ${S(b)}`, S(rsub(radd(a, b), ab))),
        h: 'indépendants : $P(A\\cap B)=P(A)\\,P(B)$, puis formule de la réunion (ou contraire : ni $A$ ni $B$)', chk: I('A\\cup B') };
      if (t === 2) return { q: `${both} : $P(A\\cap\\overline{B})$`, a: eqs(`${S(a)}\\times ${S(nb)}`, S(rmul(a, nb))), h: '$A$ et $\\overline{B}$ sont aussi indépendants', chk: I('A\\cap\\overline{B}') };
      if (t === 3) return { q: `${both} : $P(\\overline{A}\\cap\\overline{B})$`, a: eqs(`${S(na)}\\times ${S(nb)}`, S(rmul(na, nb))), h: '$\\overline{A}$ et $\\overline{B}$ sont aussi indépendants',
        chk: I('\\overline{A}\\cap\\overline{B}') };
      if (t === 4) return { q: `${both} : ${one}`, a: eqs(`${S(a)}\\times ${S(nb)}+${S(na)}\\times ${S(b)}`, S(radd(rmul(a, nb), rmul(na, b)))),
        h: 'deux cas incompatibles : $A$ sans $B$, ou $B$ sans $A$ ; $A$ et $\\overline{B}$ sont indépendants, $\\overline{A}$ et $B$ aussi', chk: I('(A\\cap\\overline{B})\\cup(\\overline{A}\\cap B)') };
      // P(B) from P(A) and P(A ∩ B) is 39.G7: here the complement of the intersection
      return { q: `${both} : $P(\\overline{A}\\cup\\overline{B})$`, a: eqs(`1-${S(a)}\\times ${S(b)}`, S(rsub(ONE, ab))), h: '$\\overline{A}\\cup\\overline{B}$ est le contraire de $A\\cap B$',
        chk: I('\\overline{A}\\cup\\overline{B}') };
    }
    const t = pick([0, 0, 0, 1, 1, 2]), X = ask => chk(`c38_disj(${rpy(a)},${rpy(b)},r'${ask}')`);
    if (t === 0) return { q: `${both} : $P(A\\cup B)$`, a: eqs(`${S(a)}+${S(b)}`, S(radd(a, b))), h: 'incompatibles : $P(A\\cap B)=0$, les probabilités s’ajoutent', chk: X('A\\cup B') };
    if (t === 1) return { q: `${both} : $P(\\overline{A}\\cap\\overline{B})$`, a: eqs(`1-${dm ? `(${S(a)}+${S(b)})` : `\\left(${S(a)}+${S(b)}\\right)`}`, S(rsub(ONE, radd(a, b)))),
      h: 'c’est le contraire de $A\\cup B$, et $P(A\\cup B)=P(A)+P(B)$ pour des événements incompatibles', chk: X('\\overline{A}\\cap\\overline{B}') };
    return { q: `${both} : $P(A\\cap\\overline{B})$`, a: `$${S(a)}$ (car $A\\cap\\overline{B}=A$)`, h: 'incompatibles : quand $A$ est réalisé, $B$ ne l’est pas', chk: X('A\\cap\\overline{B}') };
  } },

  { id: '38.G3', c: 38, l: 1, t: 'Lancer de deux dés', make() {
    const two = 'On lance deux dés équilibrés à six faces.', rb = 'On lance un dé rouge et un dé bleu, équilibrés, à six faces.', T = n => n * (n + 1) / 2;
    const ways = s => 6 - Math.abs(s - 7);     // number of couples of sum s
    const hc = 'compter les couples (premier dé, second dé) favorables : tous les couples sont équiprobables';
    const hs = 'la somme $s$ s’obtient de $s-1$ façons si $s\\leqslant 7$, de $13-s$ façons sinon';
    const hn = 'passer au contraire : aucun des deux dés ne convient';
    // [throw, event, number of favourable couples (closed formula), Python test on the couple (i, j), hint]
    const [intro, ev, cnt, pred, h] = [
      () => { const s = ri(3, 11); return [two, `que la somme des deux numéros soit égale à $${s}$`, ways(s), `i+j==${s}`, hs]; },
      () => { const s = ri(8, 11); return [two, `que la somme des deux numéros soit supérieure ou égale à $${s}$`, T(13 - s), `i+j>=${s}`, hs]; },
      () => { const s = ri(3, 6); return [two, `que la somme des deux numéros soit inférieure ou égale à $${s}$`, T(s - 1), `i+j<=${s}`, hs]; },
      () => { const m = ri(2, 6); return [two, `que le maximum des deux numéros soit égal à $${m}$`, 2 * m - 1, `max(i,j)==${m}`,
        '« maximum $\\leqslant m$ » : chacun des deux dés donne au plus $m$ ; retrancher ensuite « maximum $\\leqslant m-1$ »']; },
      () => { const m = ri(2, 5); return [two, `que le maximum des deux numéros soit inférieur ou égal à $${m}$`, m * m, `max(i,j)<=${m}`, 'le maximum est au plus $m$ quand chacun des deux dés donne au plus $m$']; },
      () => { const m = ri(1, 5); return [two, `que le minimum des deux numéros soit égal à $${m}$`, 13 - 2 * m, `min(i,j)==${m}`,
        '« minimum $\\geqslant m$ » : chacun des deux dés donne au moins $m$ ; retrancher ensuite « minimum $\\geqslant m+1$ »']; },
      () => { const m = ri(2, 5); return [two, `que le minimum des deux numéros soit supérieur ou égal à $${m}$`, (7 - m) ** 2, `min(i,j)>=${m}`, 'le minimum est au moins $m$ quand chacun des deux dés donne au moins $m$']; },
      () => { const d = ri(1, 5); return [two, `que les deux numéros diffèrent exactement de $${d}$`, 2 * (6 - d), `abs(i-j)==${d}`, 'choisir le plus petit des deux numéros, puis ne pas oublier l’ordre des deux dés']; },
      () => (ri(0, 1) ? [two, 'd’obtenir un double (deux numéros identiques)', 6, 'i==j', 'le second dé doit redonner le numéro du premier']
        : [two, 'd’obtenir deux numéros différents', 30, 'i!=j', 'passer au contraire : le second dé redonne le numéro du premier']),
      () => { const k = ri(3, 6); return [two, k === 6 ? 'd’obtenir au moins un $6$' : `qu’au moins un des deux numéros soit supérieur ou égal à $${k}$`, 36 - (k - 1) ** 2, `max(i,j)>=${k}`, hn]; },
      () => { const k = ri(3, 6); return [two, k === 6 ? 'd’obtenir exactement un $6$' : `qu’exactement un des deux numéros soit supérieur ou égal à $${k}$`, 2 * (7 - k) * (k - 1), `(i>=${k})+(j>=${k})==1`,
        'un seul des deux dés convient : deux cas symétriques (le premier dé, ou le second)']; },
      () => { const m = ri(3, 6); let n = 0; for (let s = m; s <= 12; s += m) n += ways(s);
        return [two, `que la somme des deux numéros soit un multiple de $${m}$`, n, `(i+j)%${m}==0`, `traiter chaque somme possible : ${hs}`]; },
      () => pick([[two, 'que le produit des deux numéros soit pair', 36 - 9, 'i*j%2==0', 'passer au contraire : le produit est impair quand les deux numéros le sont'],
        [two, 'que le produit des deux numéros soit impair', 9, 'i*j%2==1', 'le produit est impair quand les deux numéros le sont'],
        [two, 'que le produit des deux numéros soit un multiple de $3$', 36 - 16, 'i*j%3==0', 'passer au contraire : aucun des deux numéros n’est un multiple de $3$']]),
      () => pick([[rb, 'que le dé rouge donne un numéro strictement supérieur à celui du dé bleu', 15, 'i>j', 'par symétrie entre les deux dés, une fois les doubles écartés'],
        [rb, 'que le dé rouge donne un numéro supérieur ou égal à celui du dé bleu', 21, 'i>=j', 'par symétrie entre les deux dés : les doubles, plus la moitié du reste'],
        [rb, 'que le numéro du dé rouge soit le double de celui du dé bleu', 3, 'i==2*j', hc],
        [two, 'que l’un des deux numéros soit le double de l’autre', 6, 'i==2*j or j==2*i', `${hc} (attention à l’ordre des deux dés)`]]),
    ][pick([0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13])]();
    return { q: `${intro} Probabilité ${ev} ?`, a: eqs(...ratio(cnt, 36)), h, chk: uni('product(range(1,7),repeat=2)', `(lambda i,j: ${pred})(*u)`) };
  } },

  { id: '38.G4', c: 38, l: 1, t: 'Épreuves répétées : « tous différents », « au moins un »', make() {
    if (ri(0, 9) < 6) {
      // k draws among N equally likely results: all different, a repetition, all equal
      const c = ri(0, 3), k = c === 0 ? pick([3, 3, 4]) : pick([3, 3, 3, 4]), N = c === 0 ? 6 : until(() => ri(4, 10), N => k === 3 || N <= 6), s = pick([0, 0, 0, 1, 1, 2]);
      const [intro, evs] = [
        [`On lance $${k}$ fois un dé équilibré à six faces.`, [`d’obtenir $${k}$ numéros tous différents`, 'd’obtenir au moins deux fois le même numéro', `d’obtenir $${k}$ fois le même numéro`]],
        [`Une urne contient $${N}$ boules numérotées de $1$ à $${N}$ ; on en tire $${k}$ successivement, avec remise.`,
          [`d’obtenir $${k}$ numéros tous différents`, 'de tirer au moins deux fois la même boule', `de tirer $${k}$ fois la même boule`]],
        [`${NB[k][0].toUpperCase() + NB[k].slice(1)} amis choisissent chacun au hasard, indépendamment, un entier de $1$ à $${N}$.`,
          ['que les entiers choisis soient tous différents', 'qu’au moins deux amis choisissent le même entier', 'que tous choisissent le même entier']],
        [`${NB[k][0].toUpperCase() + NB[k].slice(1)} personnes prennent un ascenseur qui dessert $${N}$ étages ; chacune choisit son étage au hasard, indépendamment des autres.`,
          ['qu’elles descendent à des étages tous différents', 'qu’au moins deux d’entre elles descendent au même étage', 'qu’elles descendent toutes au même étage']],
      ][c];
      const fall = Array.from({ length: k }, (_, i) => N - i), nd = fall.reduce((p, v) => p * v, 1), all = frac(fall.join('\\times '), `${N}^{${k}}`), U = `product(range(${N}),repeat=${k})`;
      const hd = 'compter les suites sans répétition : un choix de moins à chaque étape, sur un total de $N^k$ suites ($N$ résultats possibles, $k$ épreuves)';
      if (s === 0) return { q: `${intro} Probabilité ${evs[0]} ?`, a: eqs(all, fl(fr(nd, N ** k))), h: hd, chk: uni(U, `len(set(u))==${k}`) };
      if (s === 1) return { q: `${intro} Probabilité ${evs[1]} ?`, a: eqs(`1-${all}`, fl(fr(N ** k - nd, N ** k))), h: `passer au contraire (« tous différents »), puis ${hd}`, chk: uni(U, `len(set(u))<${k}`) };
      return { q: `${intro} Probabilité ${evs[2]} ?`, a: eqs(frac(N, `${N}^{${k}}`), fl(fr(1, N ** (k - 1)))), h: 'le premier résultat est libre, les suivants doivent le répéter', chk: uni(U, 'len(set(u))==1') };
    }
    // k independent trials, s favourable results out of N at each trial: at least one success, or none
    // [trials, N, s, k, "at least one", "none", Python list of the results of one trial, Python test of a success v]
    const [intro, N, s, k, yes, no, one, ok] = [
      () => { const k = 3; return [`On lance $${k}$ fois un dé équilibré à six faces.`, 6, 1, k, 'd’obtenir au moins un $6$', 'de n’obtenir aucun $6$', 'range(1,7)', 'v==6']; },
      () => { const k = ri(3, 4), j = ri(0, 1); return [`On lance $${k}$ fois un dé équilibré à six faces.`, 6, 2, k,
        j ? 'd’obtenir au moins un multiple de $3$' : 'd’obtenir au moins un numéro supérieur ou égal à $5$', j ? 'de n’obtenir aucun multiple de $3$' : 'de n’obtenir que des numéros inférieurs ou égaux à $4$',
        'range(1,7)', j ? 'v%3==0' : 'v>=5']; },
      () => { const k = ri(3, 8), j = ri(0, 1); return [`On lance $${k}$ fois une pièce équilibrée.`, 2, 1, k, j ? 'd’obtenir au moins un pile' : 'd’obtenir au moins une face', '', "'PF'", j ? "v=='P'" : "v=='F'"]; },
      () => { const [a, b] = pick([[1, 2], [2, 1], [1, 3], [3, 1], [1, 4], [2, 3], [3, 2], [4, 1]]), k = a + b === 3 ? ri(2, 4) : ri(2, 3);
        return [`Une urne contient ${a === 1 ? 'une boule rouge' : `$${a}$ boules rouges`} et ${b === 1 ? 'une boule verte' : `$${b}$ boules vertes`} ; on en tire $${k}$ successivement, avec remise.`, a + b, a, k,
          'de tirer au moins une boule rouge', 'de ne tirer aucune boule rouge', `'${'R'.repeat(a)}${'V'.repeat(b)}'`, "v=='R'"]; },
    ][pick([0, 1, 1, 2, 2, 3, 3, 3])]();
    const fail = fr(N - s, N), pw = `\\left(${fl(fail)}\\right)^{${k}}`, v = fr((N - s) ** k, N ** k), U = `product(${one},repeat=${k})`;
    if (no && ri(0, 3) === 0) return { q: `${intro} Probabilité ${no} ?`, a: eqs(pw, fl(v)), h: 'épreuves indépendantes : multiplier les probabilités d’échec de chaque épreuve', chk: uni(U, `not any(${ok} for v in u)`) };
    return { q: `${intro} Probabilité ${yes} ?`, a: eqs(`1-${pw}`, fl(rsub(ONE, v))), h: 'passer au contraire : « aucun », dont la probabilité est un produit (épreuves indépendantes)', chk: uni(U, `any(${ok} for v in u)`) };
  } },

  { id: '38.G5', c: 38, l: 1, t: 'Tirage simultané de deux objets', make() {
    const t = pick([0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 3, 3]), hp = 'nombre de paires favorables, divisé par le nombre total de paires';
    if (t === 0) {
      const K = pick(KINDS), s = pick(K.same ? [0, 1, 2, 3] : [0, 1, 3]), [a, b] = until(() => [ri(2, 7), ri(2, 7)], ([a, b]) => a + b >= 5 && a + b <= 10 && (s !== 3 || b >= 3) && (K.py !== 'DC' || a < b)), n = a + b, T = binom(n, 2);
      const U = `combinations('${K.py[0].repeat(a)}${K.py[1].repeat(b)}',2)`, f = K.py[0], q = ev => `${K.intro(a, b, 2)} Probabilité ${K.verb} ${ev} ?`;
      if (s === 0) return { q: q(`deux ${K.many}`), a: eqs(frac(bin(a, 2), bin(n, 2)), ...ratio(binom(a, 2), T)), h: hp, chk: uni(U, `u.count('${f}')==2`) };
      if (s === 1) return { q: q(K.each || `exactement ${K.one}`), a: eqs(frac(`${a}\\times ${b}`, bin(n, 2)), ...ratio(a * b, T)), h: `${hp} : un objet de chaque sorte`, chk: uni(U, `u.count('${f}')==1`) };
      if (s === 2) return { q: q(`deux ${K.same}`), a: eqs(frac(`${bin(a, 2)}+${bin(b, 2)}`, bin(n, 2)), ...ratio(binom(a, 2) + binom(b, 2), T)), h: `${hp} : deux cas incompatibles, que l’on ajoute`, chk: uni(U, `u.count('${f}')!=1`) };
      return { q: q(`au moins ${K.one}`), a: eqs(`1-${frac(bin(b, 2), bin(n, 2))}`, `1-${frac(binom(b, 2), T)}`, fl(fr(T - binom(b, 2), T))), h: 'passer au contraire : les deux objets sont de l’autre sorte', chk: uni(U, `u.count('${f}')>=1`) };
    }
    if (t === 1) {
      // three colours
      const [a, b, c] = until(() => [ri(1, 4), ri(1, 4), ri(1, 4)], v => v[0] + v[1] + v[2] >= 5 && v[0] + v[1] + v[2] <= 9 && v.filter(k => k > 1).length >= 2), n = a + b + c, T = binom(n, 2);
      const nb = (k, w) => (k === 1 ? `une boule ${w}` : `$${k}$ boules ${w}s`), U = `combinations('${'R'.repeat(a)}${'V'.repeat(b)}${'B'.repeat(c)}',2)`;
      const intro = `Une urne contient ${nb(a, 'rouge')}, ${nb(b, 'verte')} et ${nb(c, 'bleue')} ; on en tire deux simultanément, au hasard.`, same = binom(a, 2) + binom(b, 2) + binom(c, 2);
      if (ri(0, 1)) return { q: `${intro} Probabilité de tirer deux boules de la même couleur ?`, a: eqs(frac([a, b, c].filter(k => k > 1).map(k => bin(k, 2)).join('+'), bin(n, 2)), ...ratio(same, T)),
        h: `${hp} : un cas par couleur, que l’on ajoute`, chk: uni(U, 'u[0]==u[1]') };
      return { q: `${intro} Probabilité de tirer deux boules de couleurs différentes ?`, a: eqs(frac(`${a}\\times ${b}+${a}\\times ${c}+${b}\\times ${c}`, bin(n, 2)), ...ratio(a * b + a * c + b * c, T)),
        h: `${hp} : un cas par paire de couleurs (ou passer au contraire)`, chk: uni(U, 'u[0]!=u[1]') };
    }
    if (t === 2) {
      // numbered tokens: e even numbers, o odd numbers
      const n = ri(5, 10), e = Math.floor(n / 2), o = n - e, T = binom(n, 2), U = `combinations(range(1,${n + 1}),2)`, k = ri(3, n - 1), par = ri(0, 1);
      const intro = `Une urne contient $${n}$ jetons numérotés de $1$ à $${n}$ ; on en tire deux simultanément, au hasard.`;
      const [ev, top, cnt, pred, h] = [
        ['que les deux numéros soient consécutifs', `${n}-1`, n - 1, 'abs(u[0]-u[1])==1', `${hp} : une paire de numéros consécutifs est déterminée par le plus petit des deux`],
        [`que les deux numéros soient ${par ? 'impairs' : 'pairs'}`, bin(par ? o : e, 2), binom(par ? o : e, 2), `u[0]%2==${par} and u[1]%2==${par}`, `${hp} : compter d’abord les jetons qui conviennent`],
        ['que la somme des deux numéros soit paire', `${bin(e, 2)}+${bin(o, 2)}`, binom(e, 2) + binom(o, 2), '(u[0]+u[1])%2==0', `${hp} : la somme est paire quand les deux numéros ont la même parité`],
        [`que le plus grand des deux numéros soit $${k}$`, `${k}-1`, k - 1, `max(u)==${k}`, `${hp} : l’autre jeton porte un numéro plus petit`],
        ['que le produit des deux numéros soit pair', `${bin(n, 2)}-${bin(o, 2)}`, T - binom(o, 2), 'u[0]*u[1]%2==0', 'passer au contraire : le produit est impair quand les deux numéros le sont'],
      ][pick([0, 0, 1, 1, 2, 3, 3, 4])];
      return { q: `${intro} Probabilité ${ev} ?`, a: eqs(frac(top, bin(n, 2)), ...ratio(cnt, T)), h, chk: uni(U, pred) };
    }
    // cards: N cards, 4 suits, N/4 values per suit; counted as ordered couples (first card, second card)
    const N = pick([32, 52]), V = N / 4, U = `combinations([(v,c) for v in range(${V}) for c in 'TKCP'],2)`;
    const intro = `On tire simultanément deux cartes d’un jeu de $${N}$ cartes ($${V}$ valeurs dans chacune des $4$ couleurs).`;
    const hk = 'compter comme si l’on tirait les cartes l’une après l’autre : (choix de la première)$\\,\\times\\,$(choix de la seconde), pour les cas favorables comme pour le total';
    const [ev, top, cnt, pred] = [
      ['d’obtenir deux cartes de même valeur (deux as, deux rois…)', `${N}\\times 3`, N * 3, 'u[0][0]==u[1][0]'],
      ['d’obtenir deux cartes de la même couleur (deux cœurs, deux piques…)', `${N}\\times ${V - 1}`, N * (V - 1), 'u[0][1]==u[1][1]'],
      ['d’obtenir deux as', '4\\times 3', 12, 'u[0][0]==0 and u[1][0]==0'],
      ['d’obtenir deux cœurs', `${V}\\times ${V - 1}`, V * (V - 1), "u[0][1]=='C' and u[1][1]=='C'"],
    ][ri(0, 3)];
    return { q: `${intro} Probabilité ${ev} ?`, a: eqs(frac(top, `${N}\\times ${N - 1}`), fl(fr(cnt, N * (N - 1)))), h: hk, chk: uni(U, pred) };
  } },

  { id: '38.G6', c: 38, l: 2, t: 'Tirage simultané de trois objets', make() {
    const hp = 'nombre de tirages favorables, divisé par le nombre total $\\binom{n}{3}$ de tirages';
    if (ri(0, 5) === 0) {
      // three colours: one ball of each colour, or at least one red ball
      const [a, b, c] = until(() => [ri(1, 4), ri(1, 4), ri(1, 4)], v => v[0] + v[1] + v[2] >= 6 && v[0] + v[1] + v[2] <= 9), n = a + b + c, T = binom(n, 3);
      const nb = (k, w) => (k === 1 ? `une boule ${w}` : `$${k}$ boules ${w}s`), U = `combinations('${'R'.repeat(a)}${'V'.repeat(b)}${'B'.repeat(c)}',3)`;
      const intro = `Une urne contient ${nb(a, 'rouge')}, ${nb(b, 'verte')} et ${nb(c, 'bleue')} ; on en tire trois simultanément, au hasard.`;
      if (ri(0, 2) || b + c < 3) return { q: `${intro} Probabilité de tirer une boule de chaque couleur ?`, a: eqs(frac(`${a}\\times ${b}\\times ${c}`, bin(n, 3)), ...ratio(a * b * c, T)),
        h: `${hp} : choisir une boule dans chaque couleur`, chk: uni(U, 'len(set(u))==3') };
      return { q: `${intro} Probabilité de tirer au moins une boule rouge ?`, a: eqs(`1-${frac(bin(b + c, 3), bin(n, 3))}`, `1-${frac(binom(b + c, 3), T)}`, fl(fr(T - binom(b + c, 3), T))),
        h: 'passer au contraire : les trois boules sont prises parmi celles qui ne sont pas rouges', chk: uni(U, "'R' in u") };
    }
    const K = pick(KINDS), s = pick(K.same ? [0, 0, 0, 1, 2, 2, 3, 4, 5] : [0, 0, 0, 1, 2, 2, 5]), k = ri(1, 2);
    // a objects of the first kind, b of the second: no event may be impossible or certain
    const [a, b] = until(() => [ri(2, 6), ri(2, 6)], ([a, b]) => a + b >= 6 && a + b <= 10 && (s !== 1 || a >= 3) && (s !== 2 || b >= 4) && (s !== 5 || b >= 3) && (K.py !== 'DC' || a < b)), n = a + b, T = binom(n, 3);
    const U = `combinations('${K.py[0].repeat(a)}${K.py[1].repeat(b)}',3)`, f = K.py[0], q = ev => `${K.intro(a, b, 3)} Probabilité ${K.verb} ${ev} ?`, c3 = m => (m < 3 ? null : bin(m, 3));
    if (s === 0) return { q: q(`exactement ${k === 1 ? K.one : `deux ${K.many}`}`), a: eqs(frac(`${bin(a, k)}\\times ${bin(b, 3 - k)}`, bin(n, 3)), ...ratio(binom(a, k) * binom(b, 3 - k), T)),
      h: `${hp} : choisir séparément dans chacune des deux sortes, puis multiplier`, chk: uni(U, `u.count('${f}')==${k}`) };
    if (s === 1) return { q: q(`trois ${K.many}`), a: eqs(frac(bin(a, 3), bin(n, 3)), ...ratio(binom(a, 3), T)), h: hp, chk: uni(U, `u.count('${f}')==3`) };
    if (s === 2) return { q: q(`au moins ${K.one}`), a: eqs(`1-${frac(bin(b, 3), bin(n, 3))}`, `1-${frac(binom(b, 3), T)}`, fl(fr(T - binom(b, 3), T))),
      h: 'passer au contraire : les trois objets sont de l’autre sorte', chk: uni(U, `u.count('${f}')>=1`) };
    const same = binom(a, 3) + binom(b, 3), sameTex = [c3(a), c3(b)].filter(Boolean).join('+');
    if (s === 3) return { q: q(`trois ${K.same}`), a: eqs(frac(sameTex, bin(n, 3)), ...ratio(same, T)), h: `${hp} : deux cas incompatibles (tout d’une sorte, ou tout de l’autre), que l’on ajoute`,
      chk: uni(U, `u.count('${f}') in (0,3)`) };
    if (s === 4) return { q: q(K.mixed), a: eqs(`1-${frac(sameTex, bin(n, 3))}`, `1-${frac(same, T)}`, fl(fr(T - same, T))), h: 'passer au contraire : les trois objets sont de la même sorte', chk: uni(U, `0<u.count('${f}')<3`) };
    return { q: q(`au plus ${K.one}`), a: eqs(frac(`${bin(b, 3)}+${a}\\times ${bin(b, 2)}`, bin(n, 3)), ...ratio(binom(b, 3) + a * binom(b, 2), T)),
      h: `${hp} : « au plus un », c’est aucun ou exactement un, deux cas incompatibles`, chk: uni(U, `u.count('${f}')<=1`) };
  } },

  { id: '38.G7', c: 38, l: 1, t: 'Dé truqué : probabilités proportionnelles', make() {
    const t = pick([0, 0, 0, 0, 1, 2, 2, 3, 3]), hw = 'attribuer un poids à chaque résultat ; la probabilité d’un événement est la somme de ses poids divisée par la somme de tous les poids';
    // n results 1..n, the weight of k is w(k) (JavaScript) = W (Python expression in k)
    let n, w, W, intro, die = true;
    if (t <= 1) {
      die = ri(0, 1) === 1; n = t === 0 ? (die ? pick([4, 6, 8]) : pick([5, 7, 9, 10])) : (die ? 4 : pick([3, 5]));
      w = k => k ** (t + 1); W = t ? 'k**2' : 'k';
      intro = die ? `Un dé truqué a $${n}$ faces numérotées de $1$ à $${n}$ ; la probabilité de la face $k$ est proportionnelle à $k${t ? '^2' : ''}$.`
        : `Une roue de loterie a $${n}$ secteurs numérotés de $1$ à $${n}$ ; la probabilité du secteur $k$ est proportionnelle à $k${t ? '^2' : ''}$.`;
    } else if (t === 2) {
      const s = pick([1, 6]), m = ri(2, 4);
      n = 6; w = k => (k === s ? m : 1); W = `(${m} if k==${s} else 1)`;
      intro = `Un dé truqué à six faces : la probabilité de la face $${s}$ est le ${['double', 'triple', 'quadruple'][m - 2]} de celle de chacune des cinq autres faces, qui sont équiprobables.`;
    } else {
      const m = ri(2, 3), par = ri(0, 1);
      n = 6; w = k => (k % 2 === par ? m : 1); W = `(${m} if k%2==${par} else 1)`;
      intro = `Un dé truqué à six faces : la probabilité de chaque face ${par ? 'impaire' : 'paire'} est le ${['double', 'triple'][m - 2]} de celle de chaque face ${par ? 'paire' : 'impaire'}.`;
    }
    const to = die ? 'd’obtenir' : 'que la roue s’arrête sur', face = die ? 'la face' : 'le secteur', j = ri(2, n), lo = ri(2, Math.max(2, n - 2)), hi = ri(Math.min(3, n - 1), n - 1);
    const half = Math.floor(n / 2), third = Math.floor(n / 3), tri = m => m * (m + 1) / 2;
    // [event, JavaScript test, Python test, sum of the favourable k (closed formula, used when the weight of k is k)]
    const [ev, ok, pred, lin] = pick([
      [`${to} ${face} $${j}$`, k => k === j, `k==${j}`, j], [`${to} ${face} $${j}$`, k => k === j, `k==${j}`, j],
      [`${to} un numéro pair`, k => k % 2 === 0, 'k%2==0', half * (half + 1)], [`${to} un numéro impair`, k => k % 2 === 1, 'k%2==1', (n - half) ** 2],
      [`${to} un numéro inférieur ou égal à $${lo}$`, k => k <= lo, `k<=${lo}`, tri(lo)], [`${to} un numéro supérieur ou égal à $${hi}$`, k => k >= hi, `k>=${hi}`, tri(n) - tri(hi - 1)],
      ...(n >= 6 ? [[`${to} un multiple de $3$`, k => k % 3 === 0, 'k%3==0', 3 * tri(third)]] : []),
    ]);
    const faces = Array.from({ length: n }, (_, i) => i + 1), tot = t === 0 ? tri(n) : faces.reduce((s, k) => s + w(k), 0), fav = t === 0 ? lin : faces.filter(ok).reduce((s, k) => s + w(k), 0);
    return { q: `${intro} Probabilité ${ev} ?`, a: eqs(...ratio(fav, tot)), h: hw, chk: chk(`c38_prob([k for k in range(1,${n + 1}) for _ in range(${W})], lambda k: ${pred})`) };
  } },

  { id: '38.G8', c: 38, l: 2, t: 'Trois événements mutuellement indépendants', make() {
    const s = pick([0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4]), dm = s === 0 && ri(0, 1) === 1;
    const vals = dm ? [1, 2, 3, 4, 5, 6, 7, 8, 9].map(k => [k, 10]) : [[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5], [2, 5], [3, 5], [4, 5]];
    // three probabilities n_i/d_i, not all equal; in fractions the product of the denominators stays small
    const P = until(() => [pick(vals), pick(vals), pick(vals)], P => new Set(P.map(String)).size > 1 && (dm || P[0][1] * P[1][1] * P[2][1] <= 60));
    const S = p => (dm ? dec(p) : fl(fr(...p))), [n1, n2, n3] = P.map(p => p[0]), [m1, m2, m3] = P.map(p => p[1] - p[0]), Dn = P[0][1] * P[1][1] * P[2][1];
    const c = ri(0, 3), pr = list(P.map(p => `$${S(p)}$`));
    const [intro, evs] = [
      [`$A$, $B$, $C$ mutuellement indépendants, $P(A)=${S(P[0])}$, $P(B)=${S(P[1])}$, $P(C)=${S(P[2])}$.`,
        ['qu’au moins un des trois se réalise', 'qu’exactement un des trois se réalise', 'qu’exactement deux des trois se réalisent', 'qu’au moins deux des trois se réalisent', 'qu’au plus un des trois se réalise']],
      [`Trois archers tirent chacun une flèche, indépendamment ; ils atteignent la cible avec les probabilités respectives ${pr}.`,
        ['que la cible soit atteinte au moins une fois', 'qu’exactement un archer atteigne la cible', 'qu’exactement deux archers atteignent la cible', 'qu’au moins deux archers atteignent la cible', 'qu’au plus un archer atteigne la cible']],
      [`Trois composants tombent en panne indépendamment les uns des autres, avec les probabilités respectives ${pr}.`,
        ['qu’au moins un composant tombe en panne', 'qu’exactement un composant tombe en panne', 'qu’exactement deux composants tombent en panne', 'qu’au moins deux composants tombent en panne', 'qu’au plus un composant tombe en panne']],
      [`Trois candidats réussissent un examen indépendamment les uns des autres, avec les probabilités respectives ${pr}.`,
        ['qu’au moins un candidat réussisse', 'qu’exactement un candidat réussisse', 'qu’exactement deux candidats réussissent', 'qu’au moins deux candidats réussissent', 'qu’au plus un candidat réussisse']],
    ][c];
    const q = `${intro} Probabilité ${evs[s]} ?`;
    const U = test => uni(`product(range(${P[0][1]}),range(${P[1][1]}),range(${P[2][1]}))`, `(u[0]<${n1})+(u[1]<${n2})+(u[2]<${n3})${test}`);
    const one = [n1 * m2 * m3, m1 * n2 * m3, m1 * m2 * n3], two = [n1 * n2 * m3, n1 * m2 * n3, m1 * n2 * n3], sm = L => L.reduce((p, v) => p + v, 0);
    const hc = 'les contraires sont aussi mutuellement indépendants : chaque cas est un produit de trois probabilités, et les cas incompatibles s’ajoutent';
    if (s === 0) {
      const none = P.map(p => S([p[1] - p[0], p[1]])).join('\\times '), v = fr(m1 * m2 * m3, Dn);
      return { q, a: eqs(`1-${none}`, S(rsub(ONE, v))), h: 'passer au contraire : aucun ne se réalise, et les contraires sont aussi mutuellement indépendants', chk: U('>=1') };
    }
    if (s === 1) return { q, a: eqs(frac(one.join('+'), Dn), fl(fr(sm(one), Dn))), h: `trois cas, selon celui qui se réalise ; ${hc}`, chk: U('==1') };
    if (s === 2) return { q, a: eqs(frac(two.join('+'), Dn), fl(fr(sm(two), Dn))), h: `trois cas, selon celui qui ne se réalise pas ; ${hc}`, chk: U('==2') };
    if (s === 3) return { q, a: eqs(frac(`${two.join('+')}+${n1 * n2 * n3}`, Dn), fl(fr(sm(two) + n1 * n2 * n3, Dn))), h: `exactement deux (trois cas), ou les trois ; ${hc}`, chk: U('>=2') };
    return { q, a: eqs(frac(`${m1 * m2 * m3}+${one.join('+')}`, Dn), fl(fr(m1 * m2 * m3 + sm(one), Dn))), h: `aucun, ou exactement un (trois cas) ; ${hc}`, chk: U('<=1') };
  } },

  { id: '38.G9', c: 38, l: 1, t: 'Formule du crible pour trois événements (ECG)', make() {
    // the eight regions of the diagram in D-ths: the three "one event only", the three "two events only", the centre, the outside
    const D = pick([10, 20, 20, 20]), big = D === 20, sym = ri(0, 3) === 0;
    const g = until(() => {
      const three = f => (sym ? Array(3).fill(f()) : [f(), f(), f()]);
      const sg = three(() => ri(1, big ? 5 : 2)), pr = three(() => ri(0, big ? 3 : 1)), t = ri(1, big ? 2 : 1);
      return { sg, pr, t, z: D - t - sg[0] - sg[1] - sg[2] - pr[0] - pr[1] - pr[2] };
    }, g => g.z >= 1 && g.pr.filter(v => !v).length <= (sym ? 0 : 1));
    const { sg: [a0, b0, c0], pr: [ab, ac, bc], t, z } = g, S = p => dec([p, D]);
    const pa = a0 + ab + ac + t, pb = b0 + ab + bc + t, pc = c0 + ac + bc + t, s1 = pa + pb + pc, s2 = ab + ac + bc + 3 * t, u = D - z;
    const base = [['A', pa], ['B', pb], ['C', pc], ['A\\cap B', ab + t], ['A\\cap C', ac + t], ['B\\cap C', bc + t]], tri = 'A\\cap B\\cap C', uni3 = 'A\\cup B\\cup C';
    const hcr = '$P(A\\cup B\\cup C)$ : somme des trois probabilités, moins celles des trois intersections deux à deux, plus celle de l’intersection des trois';
    const data = sym ? `$P(A)=P(B)=P(C)=${S(pa)}$, $P(A\\cap B)=P(A\\cap C)=P(B\\cap C)=${S(ab + t)}$` : base.map(([e, p]) => `$P(${e})=${S(p)}$`).join(', ');
    const C = (giv, ask) => chk(`c38_space([${giv.map(([e, p]) => `(r'${e}',Rational(${p},${D}))`).join(',')}], r'${ask}', 3)`);
    const s = pick([0, 0, 0, 1, 2]);
    if (s === 0) return { q: `${data}, $P(${tri})=${S(t)}$ : $P(${uni3})$`, a: eqs(`${S(s1)}-${S(s2)}+${S(t)}`, S(u)), h: hcr, chk: C([...base, [tri, t]], uni3) };
    if (s === 1) return { q: `${data}, $P(${tri})=${S(t)}$ : probabilité qu’aucun des trois événements ne se réalise`, a: eqs(`1-(${S(s1)}-${S(s2)}+${S(t)})`, S(z)),
      h: `c’est le contraire de $A\\cup B\\cup C$ ; ${hcr}`, chk: C([...base, [tri, t]], '\\overline{A}\\cap\\overline{B}\\cap\\overline{C}') };
    return { q: `${data}, $P(${uni3})=${S(u)}$ : $P(${tri})$`, a: eqs(`${S(u)}-${S(s1)}+${S(s2)}`, S(t)), h: `${hcr} ; à résoudre en $P(A\\cap B\\cap C)$`, chk: C([...base, [uni3, u]], tri) };
  } },

  { id: '38.G10', c: 38, l: 2, t: 'Ordre aléatoire : voisins, extrémités, rangs', make() {
    const n = ri(4, 8), [A, B, C] = pick(TRIOS), t = pick([0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8]), fa = k => `${k}!`;
    const photo = (three = false) => `$${n}$ amis, dont ${three ? `${A}, ${B} et ${C}` : `${A} et ${B}`}, s’alignent au hasard pour une photo.`;
    const file = (three = false) => `$${n}$ élèves, dont ${three ? `${A}, ${B} et ${C}` : `${A} et ${B}`}, se rangent au hasard en file indienne.`;
    const U = `permutations(range(${n}))`, P = pred => uni(U, pred), i = 'u.index(0)', j = 'u.index(1)', l = 'u.index(2)';
    const hb = 'coller les personnes voisines en un seul bloc, puis compter les alignements : (ordres dans le bloc)$\\,\\times\\,$(alignements des blocs), sur $n!$';
    if (t === 0) return { q: `${photo()} Probabilité que ${A} et ${B} soient côte à côte ?`, a: eqs(frac(`2\\times ${fa(n - 1)}`, fa(n)), ...ratio(2, n)), h: hb, chk: P(`abs(${i}-${j})==1`) };
    if (t === 1) return { q: `${photo()} Probabilité que ${A} et ${B} ne soient pas côte à côte ?`, a: eqs(`1-${frac(`2\\times ${fa(n - 1)}`, fa(n))}`, `1-${frac(2, n)}`, fl(fr(n - 2, n))),
      h: `passer au contraire, puis ${hb}`, chk: P(`abs(${i}-${j})!=1`) };
    if (t === 2) return { q: `${photo()} Probabilité que ${A} et ${B} occupent les deux extrémités de la rangée ?`, a: eqs(frac(`2\\times ${fa(n - 2)}`, fa(n)), ...ratio(2, n * (n - 1))),
      h: 'deux façons de placer ces deux personnes aux extrémités, puis les autres se placent librement ; sur $n!$ alignements', chk: P(`set((u[0],u[-1]))==set((0,1))`) };
    if (t === 3) return { q: `${photo(true)} Probabilité que ${A}, ${B} et ${C} soient tous les trois côte à côte (dans un ordre quelconque) ?`,
      a: eqs(frac(`3!\\times ${fa(n - 2)}`, fa(n)), ...ratio(6, n * (n - 1))), h: hb, chk: P(`max(${i},${j},${l})-min(${i},${j},${l})==2`) };
    if (t === 4) return { q: `${file()} Probabilité que ${A} soit juste devant ${B} ?`, a: eqs(frac(fa(n - 1), fa(n)), frac(1, n)), h: `${hb} ; ici l’ordre dans le bloc est imposé`, chk: P(`${j}-${i}==1`) };
    if (t === 5) {
      const m = ri(4, 8), not = ri(0, 2) === 0;
      return { q: `$${m}$ amis, dont ${A} et ${B}, s’assoient au hasard autour d’une table ronde. Probabilité que ${A} et ${B} ${not ? 'ne soient pas voisins' : 'soient voisins'} ?`,
        a: not ? eqs(`1-${frac(2, m - 1)}`, fl(fr(m - 3, m - 1))) : eqs(...ratio(2, m - 1)), h: `une fois ${A} assise, regarder où peut s’asseoir ${B} : toutes les autres places sont équiprobables`,
        chk: uni(`permutations(range(${m}))`, `((${i}-${j})%${m} in (1,${m - 1}))==${not ? 'False' : 'True'}`) };
    }
    if (t === 6) return ri(0, 1) ? { q: `${file(true)} Probabilité que ${A} soit devant ${B} et devant ${C} (pas forcément juste devant) ?`, a: '$\\frac{1}{3}$',
      h: `par symétrie : parmi ${A}, ${B} et ${C}, chacun a la même probabilité d’être le premier des trois`, chk: P(`${i}<${j} and ${i}<${l}`) }
      : { q: `${file(true)} Probabilité que ${A} soit devant ${B}, et ${B} devant ${C} (pas forcément juste devant) ?`, a: eqs(frac(1, '3!'), frac(1, 6)),
        h: 'par symétrie : les ordres relatifs possibles de ces trois élèves sont tous équiprobables', chk: P(`${i}<${j}<${l}`) };
    if (t === 7) return { q: `${photo()} Probabilité que ni ${A} ni ${B} ne soit à une extrémité de la rangée ?`, a: eqs(frac(`${n - 2}\\times ${n - 3}`, `${n}\\times ${n - 1}`), fl(fr((n - 2) * (n - 3), n * (n - 1)))),
      h: 'placer d’abord ces deux personnes : (places possibles pour la première)$\\,\\times\\,$(places restantes pour la seconde), pour les cas favorables comme pour le total', chk: P(`u[0]>1 and u[-1]>1`) };
    return { q: `${photo()} Probabilité qu’il y ait exactement une personne entre ${A} et ${B} ?`, a: eqs(frac(`2\\times ${n - 2}`, `${n}\\times ${n - 1}`), fl(fr(2 * (n - 2), n * (n - 1)))),
      h: 'placer d’abord ces deux personnes : compter les couples de places convenables parmi les $n(n-1)$ couples de places', chk: P(`abs(${i}-${j})==2`) };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
