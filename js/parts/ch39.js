// Chapter 39 — Probabilités conditionnelles (MPSI and ECG first year: no flag): definition of P_B(A), tables of
// counts, conditioning by restricting a small universe, compound probabilities, total probabilities, Bayes,
// independence (computations, then decisions), evolutions between two states p_{n+1} = a p_n + b (1 - p_n).
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where every
// probability is recomputed on an explicit universe (helpers c39_* of tools/chk/ch39.py): equiprobable outcomes
// listed one by one, or weighted outcomes whose weights must add up to 1.
import { ri, pick, until, fr, fl, radd, rmul, rdiv } from '../gen.js';
import { rsub, rpy, rcmp, dec, sized } from './lib-proba.js';

const ONE = [1, 1];
const not = p => rsub(ONE, p);
const same = (p, q) => p[0] === q[0] && p[1] === q[1];
const hund = k => fr(k, 100);
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);   // a, a+1, ..., b
// number of decimals of a rational (99 when its expansion is not finite)
const ndec = p => { const s = dec(p); return s === null ? 99 : (s.split('{,}')[1] || '').length; };
// a probability in a statement written with decimals ('d') or with fractions ('f')
const wr = (p, st) => (st === 'd' ? dec(p) : fl(p));
// answers: a quotient stays a fraction unless it is a decimal with at most two digits; sums of products stay decimals
const aq = (p, st) => (st === 'd' && ndec(p) <= 2 ? dec(p) : fl(p));
const ap = (p, st) => (st === 'd' && ndec(p) <= 4 ? dec(p) : fl(p));
const frac = (n, d) => `\\frac{${n}}{${d}}`;
const pct = k => `$${k}\\,\\%$`;
// a chain of equal expressions ending with the value, consecutive duplicates removed
const eqs = (...parts) => `$${parts.filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
// every member of the chain displayed in the answer must be equal to the value recomputed in Python
const chain = expr => ({ k: 'txt', f: `lambda ANS: c39_eq(ANS, tex, ${expr})` });
const val = expr => ({ k: 'val', f: `lambda ANS: [${expr}]` });

const ORD = ['', 'premier', 'deuxième', 'troisième', 'quatrième'];
const NUM = ['zéro', 'une', 'deux', 'trois', 'quatre'];
const COL = [['rouge', 'bleue'], ['noire', 'blanche'], ['verte', 'jaune']];
const pl = (k, w) => `$${k}$ ${w}${k > 1 ? 's' : ''}`;
// "$3$ boules rouges et $2$ bleues", and the short form "$3$ rouges et $2$ bleues"
const urn = (r, b, [c1, c2] = COL[0]) => `$${r}$ boule${r > 1 ? 's' : ''} ${c1}${r > 1 ? 's' : ''} et ${pl(b, c2)}`;
const urn2 = (r, b) => `${pl(r, 'rouge')} et ${pl(b, 'bleue')}`;

// ---------- 39.G1: P(B) and P_B(A) with a simple product ----------
const ROUND = [10, 12, 15, 16, 20, 24, 25, 30, 32, 35, 36, 40, 45, 48, 50, 60, 64, 70, 72, 75, 80, 90];
const FRS = [[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5], [2, 5], [3, 5], [4, 5], [1, 6], [5, 6], [3, 8], [5, 8], [3, 10], [7, 10]];
const FR5 = FRS.slice(0, 9);
const TENTHS = [10, 20, 25, 30, 40, 50, 60, 70, 75, 80, 90];
const simple = (n, d) => fr(n, d)[1] <= 10;

// ---------- 39.G2: tables of counts. rs/cs: after "probabilité", ri/ci: after "sachant que" ----------
const TABLES = [
  { head: 'Élèves d’une promotion', rows: ['filles', 'garçons'], cols: ['internes', 'externes'], draw: 'On choisit un élève au hasard.', R: ['F', 0], C: ['I', 0],
    rs: ['que ce soit une fille', 'que ce soit un garçon'], ri: ['c’est une fille', 'c’est un garçon'],
    cs: ['que cet élève soit interne', 'que cet élève soit externe'], ci: ['cet élève est interne', 'cet élève est externe'] },
  { head: 'Véhicules d’un parking', rows: ['voitures', 'utilitaires'], cols: ['à essence', 'électriques'], draw: 'On choisit un véhicule au hasard.', R: ['V', 0], C: ['E', 1],
    rs: ['que ce soit une voiture', 'que ce soit un utilitaire'], ri: ['c’est une voiture', 'c’est un utilitaire'],
    cs: ['que ce véhicule soit à essence', 'que ce véhicule soit électrique'], ci: ['ce véhicule est à essence', 'ce véhicule est électrique'] },
  { head: 'Candidats à un concours', rows: ['lycée A', 'lycée B'], cols: ['reçus', 'refusés'], draw: 'On choisit un candidat au hasard.', R: ['A', 0], C: ['R', 0],
    rs: ['qu’il vienne du lycée A', 'qu’il vienne du lycée B'], ri: ['ce candidat vient du lycée A', 'ce candidat vient du lycée B'],
    cs: ['qu’il soit reçu', 'qu’il soit refusé'], ci: ['ce candidat est reçu', 'ce candidat est refusé'] },
  { head: 'Membres d’un club de sport', rows: ['adultes', 'enfants'], cols: ['compétition', 'loisir'], draw: 'On choisit un membre au hasard.', R: ['E', 1], C: ['C', 0],
    rs: ['que ce soit un adulte', 'que ce soit un enfant'], ri: ['c’est un adulte', 'c’est un enfant'],
    cs: ['que ce membre soit inscrit en compétition', 'que ce membre soit inscrit en loisir'], ci: ['ce membre est inscrit en compétition', 'ce membre est inscrit en loisir'] },
  { head: 'Jetons d’un sac', rows: ['ronds', 'carrés'], cols: ['rouges', 'verts'], draw: 'On tire un jeton au hasard.', R: ['R', 0], C: ['V', 1],
    rs: ['qu’il soit rond', 'qu’il soit carré'], ri: ['ce jeton est rond', 'ce jeton est carré'],
    cs: ['qu’il soit rouge', 'qu’il soit vert'], ci: ['ce jeton est rouge', 'ce jeton est vert'] },
];
const NICE = [10, 12, 15, 16, 18, 20, 24, 25, 30, 32, 36, 40, 45, 48, 50, 60];
const tab = (cx, T) => `\\begin{array}{l|cc}&\\text{${cx.cols[0]}}&\\text{${cx.cols[1]}}\\\\\\hline\\text{${cx.rows[0]}}&${T[0][0]}&${T[0][1]}\\\\\\text{${cx.rows[1]}}&${T[1][0]}&${T[1][1]}\\end{array}`;

// ---------- events of small universes (39.G3 and 39.G8): text, JavaScript test and Python test of an outcome w ----------
const ev = (kind, t, f, py) => ({ kind, t, f, py });
const count = (U, f) => U.filter(f).length;
// two throws of a die: w = [first, second]
const U_DICE = range(1, 6).flatMap(x => range(1, 6).map(y => [x, y])), PY_DICE = 'product(range(1,7),repeat=2)';
const D = {
  sum: s => ev('sum', `la somme vaut $${s}$`, w => w[0] + w[1] === s, `sum(w)==${s}`),
  sge: s => ev('sge', `la somme vaut au moins $${s}$`, w => w[0] + w[1] >= s, `sum(w)>=${s}`),
  sle: s => ev('sle', `la somme vaut au plus $${s}$`, w => w[0] + w[1] <= s, `sum(w)<=${s}`),
  dbl: () => ev('dbl', 'les deux numéros sont égaux', w => w[0] === w[1], 'w[0]==w[1]'),
  first: k => ev('first', `le premier lancer donne $${k}$`, w => w[0] === k, `w[0]==${k}`),
  feven: () => ev('first', 'le premier lancer donne un numéro pair', w => w[0] % 2 === 0, 'w[0]%2==0'),
  one: k => ev('one', `on obtient au moins un $${k}$`, w => w.includes(k), `${k} in w`),
  max: m => ev('max', `le plus grand numéro obtenu est $${m}$`, w => Math.max(w[0], w[1]) === m, `max(w)==${m}`),
  seven: () => ev('par', 'la somme est paire', w => (w[0] + w[1]) % 2 === 0, 'sum(w)%2==0'),
  diff: () => ev('diff', 'les deux numéros sont différents', w => w[0] !== w[1], 'w[0]!=w[1]'),
};
// n tosses of a coin: w = list of 1 (pile) and 0 (face)
const tosses = n => (n ? tosses(n - 1).flatMap(w => [[...w, 1], [...w, 0]]) : [[]]);
const heads = w => w.reduce((s, v) => s + v, 0);
const K = {
  ge: k => ev('ge', `on obtient au moins ${NUM[k]} fois pile`, w => heads(w) >= k, `sum(w)>=${k}`),
  eq: k => ev('eq', `on obtient exactement ${NUM[k]} fois pile`, w => heads(w) === k, `sum(w)==${k}`),
  le: k => ev('le', `on obtient au plus ${NUM[k]} fois pile`, w => heads(w) <= k, `sum(w)<=${k}`),
  first: () => ev('rank', 'le premier lancer donne pile', w => w[0] === 1, 'w[0]==1'),
  last: () => ev('rank', 'le dernier lancer donne pile', w => w[w.length - 1] === 1, 'w[-1]==1'),
  same: n => ev('same', `les ${NUM[n]} lancers donnent le même résultat`, w => heads(w) % w.length === 0, 'len(set(w))==1'),
  mixed: () => ev('same', 'on obtient au moins une fois pile et au moins une fois face', w => heads(w) % w.length !== 0, 'len(set(w))==2'),
};
// a card of a 32-card deck: w = [rank, suit], ranks 4, 5, 6 = valet, dame, roi and 7 = as, suits 0, 1 red (0 = cœur) and 2, 3 black (2 = pique)
const U_CARDS = range(0, 7).flatMap(x => range(0, 3).map(y => [x, y])), PY_CARDS = 'product(range(8),range(4))';
const CARDS = [
  ev('suit', 'c’est un cœur', w => w[1] === 0, 'w[1]==0'),
  ev('suit', 'c’est un pique', w => w[1] === 2, 'w[1]==2'),
  ev('suit', 'c’est une carte rouge', w => w[1] < 2, 'w[1]<2'),
  ev('suit', 'c’est une carte noire', w => w[1] >= 2, 'w[1]>=2'),
  ev('suit', 'ce n’est pas un cœur', w => w[1] !== 0, 'w[1]!=0'),
  ev('rank', 'c’est un roi', w => w[0] === 6, 'w[0]==6'),
  ev('rank', 'c’est un as', w => w[0] === 7, 'w[0]==7'),
  ev('rank', 'c’est une figure', w => w[0] >= 4 && w[0] <= 6, 'w[0] in (4,5,6)'),
  ev('rank', 'ce n’est pas une figure', w => w[0] < 4 || w[0] === 7, 'w[0] not in (4,5,6)'),
  ev('both', 'c’est un roi ou un cœur', w => w[0] === 6 || w[1] === 0, 'w[0]==6 or w[1]==0'),
];
const INTRO_CARDS = E => `On tire une carte au hasard dans un jeu de $32$ cartes${E.some(e => e.t.includes('figure')) ? ' (figures : valets, dames, rois)' : ''}.`;
// an integer of 1..n: w is the integer; S is the subject of the sentence ("l’entier", "le numéro")
const isPrime = w => w > 1 && range(2, w - 1).every(d => w % d);
const INT = S => [
  () => ev('par', `${S} est pair`, w => w % 2 === 0, 'w%2==0'),
  () => ev('par', `${S} est impair`, w => w % 2 === 1, 'w%2==1'),
  () => ev('m3', `${S} est un multiple de $3$`, w => w % 3 === 0, 'w%3==0'),
  n => (n >= 8 ? ev('m4', `${S} est un multiple de $4$`, w => w % 4 === 0, 'w%4==0') : null),
  n => (n >= 10 ? ev('m5', `${S} est un multiple de $5$`, w => w % 5 === 0, 'w%5==0') : null),
  n => { const m = ri(n < 10 ? 2 : 4, n - (n < 10 ? 2 : 4)); return ev('ord', `${S} est inférieur ou égal à $${m}$`, w => w <= m, `w<=${m}`); },
  n => { const m = ri(n < 10 ? 2 : 4, n - (n < 10 ? 2 : 4)); return ev('ord', `${S} est strictement supérieur à $${m}$`, w => w > m, `w>${m}`); },
  () => ev('prime', `${S} est un nombre premier`, isPrime, 'w in (2,3,5,7,11,13,17,19,23,29)'),
];
// two random events A, B of a universe U with their counts, redrawn until ok
function twoEvents(U, drawA, drawB, ok) {
  return until(() => {
    const A = drawA(), B = drawB();
    return A && B ? { A, B, N: U.length, na: count(U, A.f), nb: count(U, B.f), nab: count(U, w => A.f(w) && B.f(w)) } : null;
  }, o => o && o.na > 0 && o.na < o.N && o.nb > 0 && o.nb < o.N && ok(o));
}
// a universe drawn at random among the four kinds: [introduction, outcomes, Python universe, events A, events B, extra rule]
function universe(kind, indep = false) {
  if (kind === 0) {
    const A = [() => D.sum(ri(4, 11)), () => D.sum(ri(5, 9)), () => D.sge(ri(8, 11)), () => D.sle(ri(4, 5)), D.dbl, () => D.first(ri(1, 6)), () => D.one(ri(1, 6)), () => D.max(ri(2, 5)), D.seven];
    const B = [() => D.sum(ri(4, 10)), () => D.sum(ri(5, 9)), () => D.sge(ri(9, 11)), () => D.sle(ri(4, 5)), D.dbl, () => D.first(ri(1, 6)), D.feven, () => D.one(ri(1, 6)), () => D.max(ri(2, 5)), D.seven, D.diff];
    return ['On lance deux fois un dé équilibré à six faces.', U_DICE, PY_DICE, () => pick(A)(), () => pick(B)(), o => (indep ? o.A.kind !== o.B.kind : !(o.A.kind === 'first' && o.B.kind === 'first'))];
  }
  if (kind === 1) {
    const n = pick([2, 3, 3, 3, 4]), k = () => ri(1, n - 1);
    const L = [() => K.ge(k()), () => K.eq(k()), () => K.eq(n), () => K.le(k()), K.first, K.last, () => K.same(n), K.mixed];
    return [`On lance ${NUM[n]} fois une pièce équilibrée.`, tosses(n), `product((1,0),repeat=${n})`, () => pick(L)(), () => pick(L)(), o => !(o.A.kind === 'rank' && o.B.kind === 'rank')];
  }
  if (kind === 2) return [INTRO_CARDS, U_CARDS, PY_CARDS, () => pick(CARDS), () => pick(CARDS), () => true];
  const n = pick(indep ? [6, 6, 8, 10, 12, 12, 20, 30] : [10, 12, 15, 20, 20, 24, 30]), die = n === 6 || (n === 12 && ri(0, 1) === 0), L = INT(die ? 'le numéro obtenu' : 'l’entier choisi');
  return [die ? `On lance un dé équilibré à ${n === 6 ? 'six' : 'douze'} faces.` : `On choisit au hasard un entier entre $1$ et $${n}$ (bornes comprises).`, range(1, n), `range(1,${n + 1})`,
    () => pick(L)(n), () => pick(L)(n), o => o.A.kind !== o.B.kind];
}
const describe = (intro, o) => `${typeof intro === 'function' ? intro([o.A, o.B]) : intro} $A$ : « ${o.A.t} » ; $B$ : « ${o.B.t} ».`;

// ---------- 39.G5 and 39.G6: two causes and an effect; rates in hundredths (more: the first cause favours the effect) ----------
const CAUSES = [
  { pc: true, x: [1, 2, 3, 4, 5, 6, 8, 10], y: [1, 2, 3, 4, 5, 6, 8, 10],
    q: (p, x, y) => `La machine A produit ${p} des pièces d’un atelier, la machine B le reste. ${x} des pièces de A et ${y} de celles de B sont défectueuses.`,
    ask: 'Probabilité qu’une pièce prise au hasard soit défectueuse ?', back: 'Une pièce prise au hasard est défectueuse : probabilité qu’elle provienne de A ?' },
  { pc: true, x: [2, 4, 5, 10], y: [10, 20, 25, 30, 40, 50],
    q: (p, x, y) => `Dans une population, ${p} des personnes sont vaccinées. Lors d’une épidémie, ${x} des vaccinés et ${y} des non-vaccinés tombent malades.`,
    ask: 'Probabilité qu’une personne prise au hasard tombe malade ?', back: 'Une personne prise au hasard est tombée malade : probabilité qu’elle soit vaccinée ?' },
  { pc: true, x: [1, 2, 3, 4, 5, 6, 8, 10], y: [1, 2, 3, 4, 5, 6, 8, 10],
    q: (p, x, y) => `Un magasin achète ${p} de ses ampoules au fournisseur A, le reste au fournisseur B. ${x} des ampoules de A et ${y} de celles de B sont défectueuses.`,
    ask: 'Probabilité qu’une ampoule prise au hasard soit défectueuse ?', back: 'Une ampoule prise au hasard est défectueuse : probabilité qu’elle provienne de A ?' },
  { pc: true, more: true, x: [30, 40, 50, 60, 70, 80, 90], y: [10, 20, 30, 40, 50, 60],
    q: (p, x, y) => `Dans un lycée, ${p} des élèves suivent l’option maths. ${x} d’entre eux et ${y} des autres obtiennent une mention au baccalauréat.`,
    ask: 'Probabilité qu’un élève pris au hasard obtienne une mention ?', back: 'Un élève pris au hasard a obtenu une mention : probabilité qu’il ait suivi l’option ?' },
  { pc: false, more: true, x: [20, 30, 40, 50, 60, 70, 80], y: [10, 20, 30, 40, 50],
    q: (p, x, y) => `Un matin, il pleut avec probabilité ${p}. Zoé est en retard avec probabilité ${x} s’il pleut, ${y} sinon.`,
    ask: 'Probabilité qu’elle soit en retard ce matin-là ?', back: 'Ce matin-là, Zoé est en retard : probabilité qu’il pleuve ?' },
  { pc: false, more: true, p: [50, 60, 70, 75, 80], x: [50, 60, 70, 80, 90], y: [20, 30, 40, 50, 60],
    q: (p, x, y) => `Au tennis, un joueur réussit sa première balle avec probabilité ${p}. Il gagne le point avec probabilité ${x} si elle est réussie, ${y} sinon.`,
    ask: 'Probabilité qu’il gagne le point ?', back: 'Il gagne le point : probabilité qu’il ait réussi sa première balle ?' },
];
// p, x, y in hundredths: P(cause), P(effect | cause), P(effect | no cause), with two products that have at most three decimals
function causes(ok) {
  return until(() => {
    const cx = pick(CAUSES), p = pick(cx.p || [20, 25, 30, 40, 50, 60, 70, 75, 80]), x = pick(cx.x), y = pick(cx.y);
    const fmt = k => (cx.pc ? pct(k) : `$${dec(hund(k))}$`);
    return { cx, p, x, y, w1: fr(p * x, 10000), w2: fr((100 - p) * y, 10000), text: cx.q(fmt(p), fmt(x), fmt(y)) };
  }, o => o.x !== o.y && (!o.cx.more || o.x > o.y) && (o.p * o.x) % 10 === 0 && ((100 - o.p) * o.y) % 10 === 0 && ok(o));
}
// how one of two urns is chosen: [P(U_1), sentence]
const HOW = [
  [[1, 6], 'On tire une boule dans $U_1$ si un dé équilibré donne $6$, dans $U_2$ sinon.'],
  [[1, 3], 'On tire une boule dans $U_1$ si un dé équilibré donne $1$ ou $2$, dans $U_2$ sinon.'],
  [[2, 3], 'On tire une boule dans $U_1$ si un dé équilibré donne au plus $4$, dans $U_2$ sinon.'],
  [[1, 4], 'On tire une boule dans $U_1$ si deux pièces équilibrées donnent toutes les deux pile, dans $U_2$ sinon.'],
];
const SIZES = [[4, 4], [5, 5], [6, 6], [10, 10], [4, 8], [8, 4], [3, 6], [6, 3], [5, 10], [10, 5], [4, 6], [6, 4], [2, 4], [4, 2]];
// two urns of different proportions of red balls: equal chances and simple sizes, or unequal chances and the same size
function twoUrns(ok) {
  return until(() => {
    const fair = ri(0, 2) > 0, [p, how] = fair ? [[1, 2], 'On choisit une urne au hasard et on y tire une boule.'] : pick(HOW);
    const [n1, n2] = fair ? pick(SIZES) : (n => [n, n])(pick([3, 4, 5, 6, 10])), r1 = ri(1, n1 - 1), r2 = ri(1, n2 - 1);
    return { p, how, n1, n2, r1, r2, w1: rmul(p, fr(r1, n1)), w2: rmul(not(p), fr(r2, n2)), py: `c39_urns([(${rpy(p)},${r1},${n1 - r1}),(${rpy(not(p))},${r2},${n2 - r2})])`,
      text: `Urne $U_1$ : ${urn(r1, n1 - r1)} ; urne $U_2$ : ${urn2(r2, n2 - r2)}.` };
  }, o => o.r1 * o.n2 !== o.r2 * o.n1 && ok(o));
}
// one branch over the sum of the branches, with the weights written as decimals or as fractions
const bayes = (w1, w2, st) => frac(wr(w1, st), `${wr(w1, st)}+${wr(w2, st)}`);

// ---------- 39.G9: two states. a = P(state stays 1), b = P(0 -> 1); out: the statement gives 1 - a ----------
const EVOL = [
  { rule: (a, b) => `Un joueur gagne une partie avec probabilité $${a}$ s’il a gagné la précédente, $${b}$ s’il l’a perdue.`,
    pn: 'On note $p_n$ la probabilité qu’il gagne la $n$-ième partie.', start: ['Il perd la première partie.', 'Il gagne la première partie.'], ask: 'Probabilité qu’il gagne la troisième ?' },
  { rule: (a, b) => `Il pleut un jour donné avec probabilité $${a}$ s’il a plu la veille, $${b}$ sinon.`,
    pn: 'On note $p_n$ la probabilité qu’il pleuve le jour $n$.', start: ['Il ne pleut pas aujourd’hui.', 'Il pleut aujourd’hui.'], ask: 'Probabilité qu’il pleuve après-demain ?' },
  { rule: (a, b) => `Un basketteur réussit un lancer franc avec probabilité $${a}$ s’il a réussi le précédent, $${b}$ s’il l’a manqué.`,
    pn: 'On note $p_n$ la probabilité qu’il réussisse le $n$-ième lancer.', start: ['Il manque le premier lancer.', 'Il réussit le premier lancer.'], ask: 'Probabilité qu’il réussisse le troisième ?' },
  { out: true, rule: (al, b) => `Un pion saute entre deux cases A et B : à chaque étape, il change de case avec probabilité $${al}$ s’il est en A, $${b}$ s’il est en B.`,
    pn: 'On note $p_n$ la probabilité qu’il soit en A après $n$ étapes.', start: ['Il part de B.', 'Il part de A.'], ask: 'Probabilité qu’il soit en A après deux étapes ?' },
  { out: true, rule: (al, b) => `Une machine en marche tombe en panne le lendemain avec probabilité $${al}$ ; en panne, elle est réparée pour le lendemain avec probabilité $${b}$.`,
    pn: 'On note $p_n$ la probabilité qu’elle soit en marche le jour $n$.', start: ['Elle est en panne aujourd’hui.', 'Elle est en marche aujourd’hui.'], ask: 'Probabilité qu’elle soit en marche après-demain ?' },
];

export const FAMILIES = [
  { id: '39.G1', c: 39, l: 1, t: 'Définition : $P_B(A)$, $P(A\\cap B)$, $P(B)$', make() {
    const st = pick(['d', 'd', 'f']);
    // P(B), P_B(A) and their product P(A ∩ B); with decimals, P(B) = u/100 and P(A ∩ B) = w/100
    let u, w, pb, c;
    if (st === 'd') { u = pick(ROUND); w = pick(range(1, u - 1).filter(v => simple(v, u))); pb = hund(u); c = fr(w, u); } else [pb, c] = until(() => [pick(FRS), pick(FRS)], ([p, q]) => rmul(p, q)[1] <= 30);
    const ab = rmul(pb, c), P = p => wr(p, st), J = (pa = ab) => `c39_joint(${rpy(pa)},${rpy(pb)},${rpy(ab)})`;
    const HD = '$P_B(A)=\\frac{P(A\\cap B)}{P(B)}$ : on divise par la probabilité de la condition';
    const quo = (num, den, v) => (st === 'd' ? eqs(frac(num, den), aq(v, st)) : `$${fl(v)}$`);
    let t = pick([0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6]);
    if (t === 1) {
      // P(A) is given too: the trap is to divide by the wrong probability
      const cands = st === 'd' ? range(w + 1, 95).filter(k => k % 5 === 0 && k !== u && k + u - w <= 100 && simple(w, k)).map(hund)
        : FRS.map(q => rdiv(ab, q)).filter(pa => rcmp(pa, ONE) < 0 && !same(pa, pb) && pa[1] <= 12 && rcmp(radd(pa, pb), radd(ONE, ab)) <= 0);
      if (!cands.length) t = 0;
      else {
        const pa = pick(cands), gA = ri(0, 1) === 1, v = gA ? rdiv(ab, pa) : c;
        return { q: `$P(A)=${P(pa)}$, $P(B)=${P(pb)}$ et $P(A\\cap B)=${P(ab)}$ : $${gA ? 'P_A(B)' : 'P_B(A)'}$`, a: quo(P(ab), P(gA ? pa : pb), v),
          h: gA ? '$P_A(B)=\\frac{P(A\\cap B)}{P(A)}$ : on divise par la probabilité de la condition' : HD,
          chk: chain(`c39_pw(${J(pa)}, lambda w: w[${gA ? 1 : 0}], lambda w: w[${gA ? 0 : 1}])`) };
      }
    }
    if (t === 0) return { q: `$P(B)=${P(pb)}$ et $P(A\\cap B)=${P(ab)}$ : $P_B(A)$`, a: quo(P(ab), P(pb), c), h: HD, chk: chain(`c39_pw(${J()}, lambda w: w[0], lambda w: w[1])`) };
    if (t === 2) return { q: `$P(B)=${P(pb)}$ et $P_B(A)=${aq(c, st)}$ : $P(A\\cap B)$`, a: eqs(`${P(pb)}\\times ${aq(c, st)}`, ap(ab, st)), h: '$P(A\\cap B)=P(B)\\,P_B(A)$',
      chk: val(`c39_pw(c39_joint(ANS,${rpy(pb)},ANS), lambda w: w[0], lambda w: w[1])-${rpy(c)}`) };
    if (t === 3) return { q: `$P(A\\cap B)=${P(ab)}$ et $P_B(A)=${aq(c, st)}$ : $P(B)$`, a: `$${P(pb)}$`, h: '$P(A\\cap B)=P(B)\\,P_B(A)$ : une équation d’inconnue $P(B)$',
      chk: val(`c39_pw(c39_joint(${rpy(ab)},ANS,${rpy(ab)}), lambda w: w[0], lambda w: w[1])-${rpy(c)}`) };
    if (t === 4) return { q: `$P(B)=${P(pb)}$ et $P(A\\cap B)=${P(ab)}$ : $P_B(\\overline{A})$`, a: st === 'd' ? eqs(`1-${frac(P(ab), P(pb))}`, aq(not(c), st)) : `$${fl(not(c))}$`,
      h: '$P_B$ est une probabilité : $P_B(\\overline{A})=1-P_B(A)$', chk: chain(`c39_pw(${J()}, lambda w: not w[0], lambda w: w[1])`) };
    if (t === 5) {
      const nab = rsub(pb, ab);
      return { q: `$P(A\\cap B)=${P(ab)}$ et $P(\\overline{A}\\cap B)=${P(nab)}$ : $P_B(A)$`, a: quo(P(ab), `${P(ab)}+${P(nab)}`, c),
        h: '$P(B)=P(A\\cap B)+P(\\overline{A}\\cap B)$, puis $P_B(A)=\\frac{P(A\\cap B)}{P(B)}$',
        chk: chain(`c39_pw(c39_joint(${rpy(ab)},${rpy(ab)}+${rpy(nab)},${rpy(ab)}), lambda w: w[0], lambda w: w[1])`) };
    }
    return { q: `$P(B)=${P(pb)}$ et $P_B(\\overline{A})=${aq(not(c), st)}$ : $P(A\\cap B)$`, a: eqs(`${P(pb)}\\times ${aq(c, st)}`, ap(ab, st)),
      h: '$P_B(A)=1-P_B(\\overline{A})$, puis $P(A\\cap B)=P(B)\\,P_B(A)$', chk: val(`c39_pw(c39_joint(ANS,${rpy(pb)},ANS), lambda w: not w[0], lambda w: w[1])-${rpy(not(c))}`) };
  } },

  { id: '39.G2', c: 39, l: 1, t: 'Tableau d’effectifs : probabilité conditionnelle', make() {
    const cx = pick(TABLES), dir = ri(0, 1), i = ri(0, 1), j = ri(0, 1), easy = ri(0, 3) > 0;
    // dir 0: the row i given the column j; dir 1: the column j given the row i. n is the cell (i, j), tot the total of the condition
    const { T, n, tot } = until(() => {
      const tot = pick(NICE), n = ri(2, tot - 2), x = ri(3, 30), y = ri(3, 30), T = [[0, 0], [0, 0]];
      T[i][j] = n; T[1 - i][1 - j] = y;
      if (dir === 0) { T[1 - i][j] = tot - n; T[i][1 - j] = x; } else { T[i][1 - j] = tot - n; T[1 - i][j] = x; }
      return { T, n, tot };
    }, o => new Set(o.T.flat()).size === 4 && o.T.flat().every(v => v <= 40) && o.n + (dir === 0 ? o.T[i][1 - j] : o.T[1 - i][j]) !== o.tot && (!easy || fr(o.n, o.tot)[1] <= 10));
    const [RL, Ri] = cx.R, [CL, Ci] = cx.C, bar = (L, yes) => (yes ? L : `\\overline{${L}}`);
    const rowL = bar(RL, i === Ri), colL = bar(CL, j === Ci);
    const ask = ri(0, 1) ? `$${RL}$ : « ${cx.ri[Ri]} », $${CL}$ : « ${cx.ci[Ci]} ». Calculer $${dir === 0 ? `P_{${colL}}(${rowL})` : `P_{${rowL}}(${colL})`}$.`
      : `Sachant que ${dir === 0 ? cx.ci[j] : cx.ri[i]}, probabilité ${dir === 0 ? cx.rs[i] : cx.cs[j]} ?`;
    return { q: `${cx.head} : $${tab(cx, T)}$ ${cx.draw} ${ask}`, a: eqs(frac(n, `${n}+${tot - n}`), fl(fr(n, tot))),
      h: `« sachant » : ne regarder que la ${dir === 0 ? 'colonne' : 'ligne'} de la condition, dont le total sert de dénominateur`,
      chk: chain(`c39_p(c39_table(${JSON.stringify(T)}), lambda w: w[${dir}]==${dir === 0 ? i : j}, lambda w: w[${1 - dir}]==${dir === 0 ? j : i})`) };
  } },

  { id: '39.G3', c: 39, l: 1, t: 'Conditionner en restreignant l’univers', k: 'Calculer $P_B(A)$ (fraction irréductible).', make() {
    const [intro, U, py, drawA, drawB, rule] = universe(pick([0, 0, 0, 1, 1, 2, 3, 3]));
    // the outcomes of B are few enough to be listed in the head
    const o = twoEvents(U, drawA, drawB, o => rule(o) && o.nab > 0 && o.nab < o.nb && o.nb >= 3 && (o.nb <= 18 || (o.B.kind === 'diff' && ['sum', 'one'].includes(o.A.kind))));
    return { q: describe(intro, o), a: eqs(frac(o.nab, o.nb), fl(fr(o.nab, o.nb))), h: 'ne garder que les issues qui réalisent $B$, puis compter parmi elles celles qui réalisent $A$',
      chk: chain(`c39_p(${py}, lambda w: ${o.A.py}, lambda w: ${o.B.py})`) };
  } },

  { id: '39.G4', c: 39, l: 1, t: 'Probabilités composées : tirages successifs', make() {
    const t = pick([0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 5]);
    const prod = F => F.map(([n, d]) => frac(n, d)).join('\\times '), value = F => F.reduce((s, [n, d]) => rmul(s, fr(n, d)), ONE);
    const HU = 'probabilités composées : à chaque tirage, la proportion de boules favorables parmi celles qui restent, puis on multiplie';
    if (t <= 1) {
      // k draws without replacement, a given sequence of colours
      const cols = pick(COL), { N, r, k, pat, F } = until(() => {
        const N = ri(5, 10), r = ri(2, N - 2), k = t === 1 ? pick([2, 3]) : pick([2, 2, 3]);
        const pat = t === 1 ? 'B'.repeat(k - 1) + 'R' : range(1, k).map(() => pick(['R', 'B'])).join('');
        let left = { R: r, B: N - r }, tot = N;
        const F = [...pat].map(ch => [left[ch]--, tot--]);
        return { N, r, k, pat, F };
      }, o => o.F.every(([n]) => n > 0) && value(o.F)[1] <= 126);
      const name = ch => cols[ch === 'R' ? 0 : 1], kk = k === 2 ? 'deux' : 'trois';
      const what = t === 1 ? `Probabilité que la première boule ${cols[0]} apparaisse au ${ORD[k]} tirage ?`
        : new Set(pat).size === 1 ? `Probabilité que les ${kk} boules soient ${name(pat[0])}s ?`
          : `Probabilité d’obtenir, dans cet ordre, ${k === 2 ? `une ${name(pat[0])} puis une ${name(pat[1])}` : `une ${name(pat[0])}, une ${name(pat[1])} puis une ${name(pat[2])}`} ?`;
      return { q: `Une urne contient ${urn(r, N - r, cols)}. ${t === 1 ? 'On tire les boules une à une, sans remise.' : `On en tire ${kk} successivement et sans remise.`} ${what}`,
        a: eqs(prod(F), fl(value(F))), h: HU, chk: chain(`c39_p(permutations('${'R'.repeat(r)}${'B'.repeat(N - r)}',${k}), lambda w: ''.join(w)=='${pat}')`) };
    }
    if (t === 2) {
      // one good object among n, tried one after the other
      const n = ri(4, 10), k = ri(2, Math.min(4, n - 1)), fail = ri(0, 2) === 0, F = range(1, fail ? k : k - 1).map(i => [n - i, n - i + 1]);
      if (!fail) F.push([1, n - k + 1]);
      const [intro, hit, miss] = pick([
        [`Une seule des $${n}$ clés d’un trousseau ouvre la porte. On les essaie une à une, dans un ordre choisi au hasard.`,
          `Probabilité que la porte s’ouvre au ${ORD[k]} essai ?`, `Probabilité que les ${NUM[k]} premiers essais échouent ?`],
        [`Une seule des $${n}$ ampoules d’un lot est défectueuse. On les teste une à une, dans un ordre choisi au hasard.`,
          `Probabilité de trouver l’ampoule défectueuse au ${ORD[k]} test ?`, `Probabilité que les ${NUM[k]} premières ampoules testées fonctionnent ?`],
      ]);
      return { q: `${intro} ${fail ? miss : hit}`, a: eqs(prod(F), fl(value(F))), h: 'multiplier les probabilités conditionnelles successives : à chaque essai, il reste un objet de moins',
        chk: chain(`c39_p(permutations(range(${n}),${k}), lambda w: ${fail ? '0 not in w' : 'w[-1]==0'})`) };
    }
    if (t === 3) {
      // the ball drawn is put back with c more balls of its colour
      const cols = pick(COL), [r, b] = until(() => [ri(1, 5), ri(1, 5)], ([r, b]) => r + b >= 3 && r + b <= 8), c = ri(1, 3), pat = pick(['RR', 'RB', 'BR', 'BB']), N = r + b;
      const n1 = pat[0] === 'R' ? r : b, n2 = (pat[1] === 'R' ? r : b) + (pat[0] === pat[1] ? c : 0), F = [[n1, N], [n2, N + c]], name = ch => cols[ch === 'R' ? 0 : 1];
      return { q: `Une urne contient ${urn(r, b, cols)}. On tire une boule, on la remet avec ${c === 1 ? 'une autre' : `$${c}$ autres`} de la même couleur, puis on tire de nouveau. Probabilité d’obtenir ${pat[0] === pat[1] ? `deux ${name(pat[0])}s` : `une ${name(pat[0])} puis une ${name(pat[1])}`} ?`,
        a: eqs(prod(F), fl(value(F))), h: 'probabilités composées : recompter le contenu de l’urne avant le second tirage', chk: chain(`c39_p(c39_refill(${r},${b},${c}), lambda w: ''.join(w)=='${pat}')`) };
    }
    if (t === 4) {
      // eliminatory stages: j = 0 for "every stage passed", else the stage that is failed
      const { k, ps, j, v } = until(() => {
        const k = pick([2, 2, 3]), ps = range(1, k).map(() => pick([90, 80, 75, 70, 60, 50, 40, 25, 20])), j = pick([0, 0, ...range(2, k)]);
        const v = ps.map((p, i) => (j === 0 || i + 1 < j ? hund(p) : i + 1 === j ? hund(100 - p) : ONE)).reduce(rmul, ONE);
        return { k, ps, j, v };
      }, o => ndec(o.v) <= 3);
      const P = ps.map(p => dec(hund(p))), kk = k === 2 ? 'deux' : 'trois';
      const [intro, all, lost] = pick([
        [`À un concours à ${kk} épreuves éliminatoires, un candidat réussit la première avec probabilité $${P[0]}$, puis la deuxième (s’il y accède) avec probabilité $${P[1]}$${k === 3 ? `, puis la troisième (s’il y accède) avec probabilité $${P[2]}$` : ''}.`,
          `Probabilité qu’il réussisse les ${kk} épreuves ?`, `Probabilité qu’il soit éliminé à la ${ORD[j]} épreuve ?`],
        [`Un jeu s’arrête au premier échec. Un joueur franchit le niveau 1 avec probabilité $${P[0]}$, puis le niveau 2 (s’il y accède) avec probabilité $${P[1]}$${k === 3 ? `, puis le niveau 3 (s’il y accède) avec probabilité $${P[2]}$` : ''}.`,
          `Probabilité qu’il franchisse les ${kk} niveaux ?`, `Probabilité qu’il échoue au niveau ${j} ?`],
      ]);
      const terms = ps.slice(0, j || k).map((p, i) => dec(hund(i + 1 === j ? 100 - p : p)));
      return { q: `${intro} ${j ? lost : all}`, a: eqs(terms.join('\\times '), dec(v)), h: 'probabilités composées : $P(A_1\\cap A_2)=P(A_1)\\,P_{A_1}(A_2)$, on multiplie le long du chemin',
        chk: chain(`c39_pw(c39_stages([${ps.map(p => rpy(hund(p))).join(',')}]), lambda w: w==${j})`) };
    }
    // two cards without replacement: card c of a deck of m cards has rank c % (m/4) (0 = roi, 1 = dame, 2 = valet, 3 = as) and suit c // (m/4) (0, 1 red, 0 = cœur, 2 = pique)
    const { m, label, F, py } = until(() => {
      const m = pick([32, 32, 52]), s = m / 4;
      const [label, n1, n2, py] = pick([
        ['deux rois', 4, 3, `all(c%${s}==0 for c in w)`], ['deux as', 4, 3, `all(c%${s}==3 for c in w)`], ['deux cœurs', s, s - 1, `all(c//${s}==0 for c in w)`],
        ['deux cartes rouges', 2 * s, 2 * s - 1, `all(c//${s}<2 for c in w)`], ['deux figures (valets, dames ou rois)', 12, 11, `all(c%${s}<3 for c in w)`],
        ['un roi puis une dame', 4, 4, `w[0]%${s}==0 and w[1]%${s}==1`], ['un cœur puis un pique', s, s, `w[0]//${s}==0 and w[1]//${s}==2`],
        ['une carte rouge puis une carte noire', 2 * s, 2 * s, `w[0]//${s}<2 and w[1]//${s}>=2`],
      ]);
      return { m, label, F: [[n1, m], [n2, m - 1]], py };
    }, o => value(o.F)[1] <= 300);
    return { q: `On tire successivement et sans remise deux cartes d’un jeu de $${m}$ cartes. Probabilité d’obtenir ${label} ?`, a: eqs(prod(F), fl(value(F))),
      h: 'probabilités composées : après la première carte, il reste une carte de moins dans le jeu', chk: chain(`c39_p(permutations(range(${m}),2), lambda w: ${py})`) };
  } },

  { id: '39.G5', c: 39, l: 1, t: 'Probabilités totales', make() {
    const t = pick([0, 0, 0, 1, 1, 1, 2, 2, 3, 4]);
    const HT = 'probabilités totales : $P(B)=P(A)\\,P_A(B)+P(\\overline{A})\\,P_{\\overline{A}}(B)$';
    if (t === 0 && ri(0, 3) === 0) {
      // three urns of the same size chosen with equal chances
      const n = pick([4, 5, 6, 8, 10]), R = until(() => [ri(1, n - 1), ri(1, n - 1), ri(1, n - 1)], R => new Set(R).size === 3);
      return { q: `Trois urnes contiennent chacune $${n}$ boules, dont respectivement $${R[0]}$, $${R[1]}$ et $${R[2]}$ rouges. On choisit une urne au hasard, puis on y tire une boule. Probabilité qu’elle soit rouge ?`,
        a: eqs(`\\frac{1}{3}\\left(${R.map(r => frac(r, n)).join('+')}\\right)`, fl(fr(R[0] + R[1] + R[2], 3 * n))), h: 'probabilités totales : conditionner par l’urne choisie, puis additionner les trois chemins',
        chk: chain(`c39_pw(c39_urns([${R.map(r => `(Rational(1,3),${r},${n - r})`).join(',')}]), lambda w: w[1]=='R')`) };
    }
    if (t === 0) {
      const red = ri(0, 2) > 0, o = twoUrns(o => radd(o.w1, o.w2)[1] <= 40), k1 = red ? o.r1 : o.n1 - o.r1, k2 = red ? o.r2 : o.n2 - o.r2;
      return { q: `${o.text} ${o.how} Probabilité qu’elle soit ${red ? 'rouge' : 'bleue'} ?`,
        a: eqs(`${fl(o.p)}\\times${frac(k1, o.n1)}+${fl(not(o.p))}\\times${frac(k2, o.n2)}`, fl(radd(rmul(o.p, fr(k1, o.n1)), rmul(not(o.p), fr(k2, o.n2))))),
        h: 'probabilités totales : conditionner par l’urne choisie, puis additionner les deux chemins', chk: chain(`c39_pw(${o.py}, lambda w: w[1]=='${red ? 'R' : 'B'}')`) };
    }
    if (t === 1) {
      const o = causes(() => true), D2 = k => dec(hund(k));
      return { q: `${o.text} ${o.cx.ask}`, a: eqs(`${D2(o.p)}\\times ${D2(o.x)}+${D2(100 - o.p)}\\times ${D2(o.y)}`, dec(radd(o.w1, o.w2))), h: HT,
        chk: chain(`c39_pw(c39_tree([(${rpy(hund(o.p))},${rpy(hund(o.x))}),(${rpy(hund(100 - o.p))},${rpy(hund(o.y))})]), lambda w: w[1]==1)`) };
    }
    if (t === 2) {
      // a later draw without replacement and without information: the same law as the first draw
      const N = ri(5, 10), r = ri(2, N - 2), b = N - r, k = pick([2, 2, 3]), v = fr(r, N);
      const why = what => ` : comme au premier tirage, car ${what} a autant de chances que les autres de sortir à ce rang`;
      const h = 'conditionner par les tirages précédents… ou remarquer que rien ne distingue ce tirage du premier';
      if (ri(0, 2) === 0) return { q: `Un chapeau contient $${N}$ billets, dont $${r}$ sont gagnants. ${k === 2 ? 'Deux' : 'Trois'} personnes tirent chacune un billet, l’une après l’autre, sans remise. Probabilité que la ${ORD[k]} personne tire un billet gagnant ?`,
        a: `$${fl(v)}$${why('chaque billet')}`, h, chk: chain(`c39_p(permutations('${'R'.repeat(r)}${'B'.repeat(b)}',${k}), lambda w: w[-1]=='R')`) };
      const cols = pick(COL);
      return { q: `Une urne contient ${urn(r, b, cols)}. On en tire ${k === 2 ? 'deux' : 'trois'} successivement et sans remise. Probabilité que la ${ORD[k]} boule tirée soit ${cols[0]} ?`,
        a: (k === 2 ? eqs(`${frac(r, N)}\\times${frac(r - 1, N - 1)}+${frac(b, N)}\\times${frac(r, N - 1)}`, fl(v)) : `$${fl(v)}$`) + why('chaque boule'), h,
        chk: chain(`c39_p(permutations('${'R'.repeat(r)}${'B'.repeat(b)}',${k}), lambda w: w[-1]=='R')`) };
    }
    if (t === 3) {
      // a ball goes from the first urn to the second one
      const [r1, b1, r2, b2] = until(() => [ri(1, 4), ri(1, 4), ri(1, 4), ri(1, 4)], ([r1, b1, r2, b2]) => r1 + b1 >= 3 && r2 + b2 >= 3 && r1 + b1 <= 6);
      const n1 = r1 + b1, n2 = r2 + b2 + 1;
      return { q: `Urne $U_1$ : ${urn(r1, b1)} ; urne $U_2$ : ${urn2(r2, b2)}. On tire une boule de $U_1$, on la place dans $U_2$, puis on tire une boule de $U_2$. Probabilité que cette dernière soit rouge ?`,
        a: eqs(`${frac(r1, n1)}\\times${frac(r2 + 1, n2)}+${frac(b1, n1)}\\times${frac(r2, n2)}`, fl(fr(r1 * (r2 + 1) + b1 * r2, n1 * n2))),
        h: 'probabilités totales : conditionner par la couleur de la boule déplacée', chk: chain(`c39_p(c39_move(${r1},${b1},${r2},${b2}), lambda w: w[1]=='R')`) };
    }
    // the answer is known, or chosen at random among m
    const st = pick(['d', 'f']), m = ri(2, 5), p = st === 'd' ? hund(pick([20, 40, 50, 60, 80])) : pick(FR5), v = radd(p, rmul(not(p), fr(1, m)));
    return { q: `Une question de QCM propose $${m}$ réponses, dont une seule juste. Un élève connaît la réponse avec probabilité $${wr(p, st)}$ ; sinon, il répond au hasard. Probabilité qu’il réponde juste ?`,
      a: eqs(`${wr(p, st)}+${wr(not(p), st)}\\times${frac(1, m)}`, aq(v, st)), h: HT, chk: chain(`c39_pw(c39_tree([(${rpy(p)},1),(${rpy(not(p))},Rational(1,${m}))]), lambda w: w[1]==1)`) };
  } },

  { id: '39.G6', c: 39, l: 2, t: 'Formule de Bayes', make() {
    const t = pick([0, 0, 1, 1, 2, 2, 3, 4, 5]);
    const HB = 'formule de Bayes : $P_B(A)=\\frac{P(A)\\,P_A(B)}{P(A)\\,P_A(B)+P(\\overline{A})\\,P_{\\overline{A}}(B)}$, la branche voulue sur la somme des branches';
    const post = (w1, w2) => rdiv(w1, radd(w1, w2));
    if (t === 0) {
      const first = ri(0, 2) > 0, o = twoUrns(o => post(o.w1, o.w2)[1] <= 30), [u, v] = first ? [o.w1, o.w2] : [o.w2, o.w1];
      return { q: `${o.text} ${o.how} La boule tirée est rouge : probabilité qu’elle provienne de $U_${first ? 1 : 2}$ ?`, a: eqs(bayes(u, v, 'f'), fl(post(u, v))), h: HB,
        chk: chain(`c39_pw(${o.py}, lambda w: w[0]==${first ? 0 : 1}, lambda w: w[1]=='R')`) };
    }
    if (t === 1) {
      const o = causes(o => post(o.w1, o.w2)[1] <= 30);
      return { q: `${o.text} ${o.cx.back}`, a: eqs(bayes(o.w1, o.w2, 'd'), fl(post(o.w1, o.w2))), h: HB,
        chk: chain(`c39_pw(c39_tree([(${rpy(hund(o.p))},${rpy(hund(o.x))}),(${rpy(hund(100 - o.p))},${rpy(hund(o.y))})]), lambda w: w[0]==0, lambda w: w[1]==1)`) };
    }
    if (t === 2) {
      // a rare cause and an imperfect detector: a, b, c in hundredths
      const { a, b, c, w1, w2 } = until(() => {
        const a = pick([1, 2, 4, 5, 10, 20]), b = pick([80, 90, 95, 96, 98, 99]), c = pick([1, 2, 4, 5, 10, 20]);
        return { a, b, c, w1: fr(a * b, 10000), w2: fr((100 - a) * c, 10000) };
      }, o => post(o.w1, o.w2)[1] <= 40);
      const q = pick([
        `Une maladie touche ${pct(a)} d’une population. Un test est positif pour ${pct(b)} des malades et pour ${pct(c)} des non-malades. Une personne prise au hasard a un test positif : probabilité qu’elle soit malade ?`,
        `${pct(a)} des courriels reçus sont indésirables. Un filtre bloque ${pct(b)} des courriels indésirables et, à tort, ${pct(c)} des autres. Un courriel vient d’être bloqué : probabilité qu’il soit indésirable ?`,
        `${pct(a)} des pièces produites sont défectueuses. Un contrôle rejette ${pct(b)} des pièces défectueuses et, à tort, ${pct(c)} des autres. Une pièce vient d’être rejetée : probabilité qu’elle soit défectueuse ?`,
      ]);
      return { q, a: eqs(bayes(w1, w2, 'd'), fl(post(w1, w2))), h: HB,
        chk: chain(`c39_pw(c39_tree([(${rpy(hund(a))},${rpy(hund(b))}),(${rpy(hund(100 - a))},${rpy(hund(c))})]), lambda w: w[0]==0, lambda w: w[1]==1)`) };
    }
    if (t === 3) {
      const st = pick(['d', 'f']), m = ri(2, 5), p = st === 'd' ? hund(pick([20, 40, 50, 60, 80])) : pick(FR5), w2 = rmul(not(p), fr(1, m)), st2 = st === 'd' && ndec(w2) <= 3 ? 'd' : 'f';
      return { q: `Une question de QCM propose $${m}$ réponses, dont une seule juste. Un élève connaît la réponse avec probabilité $${wr(p, st)}$ ; sinon, il répond au hasard. Il a répondu juste : probabilité qu’il ait connu la réponse ?`,
        a: eqs(bayes(p, w2, st2), fl(post(p, w2))), h: HB, chk: chain(`c39_pw(c39_tree([(${rpy(p)},1),(${rpy(not(p))},Rational(1,${m}))]), lambda w: w[0]==0, lambda w: w[1]==1)`) };
    }
    if (t === 4) {
      // one coin with two "pile" sides among n coins, k tosses that all give "pile"
      const n = ri(2, 9), k = pick([1, 1, 2, 3]), w1 = fr(1, n), w2 = fr(n - 1, n * 2 ** k);
      const toss = k === 1 ? 'on la lance : on obtient pile' : `on la lance ${NUM[k]} fois : on obtient ${NUM[k]} fois pile`;
      return { q: `Un sac contient $${n}$ pièces : une truquée, à deux côtés « pile », et ${n === 2 ? 'une équilibrée' : `$${n - 1}$ équilibrées`}. On en tire une au hasard et ${toss}. Probabilité que ce soit la pièce truquée ?`,
        a: eqs(bayes(w1, w2, 'f'), fl(post(w1, w2))), h: HB, chk: chain(`c39_pw(c39_coins(${n},${k}), lambda w: w[0]==0, lambda w: w[1]=='P'*${k})`) };
    }
    // the past given the future: first ball given the colour of the second one
    const N = ri(5, 10), r = ri(2, N - 2), b = N - r, red = ri(0, 1) === 1, v = fr(red ? r - 1 : b, N - 1);
    return { q: `On tire successivement et sans remise deux boules d’une urne contenant ${urn(r, b)}. La deuxième est rouge : probabilité que la première ait été ${red ? 'rouge' : 'bleue'} ?`,
      a: eqs(`\\frac{${frac(red ? r : b, N)}\\times${frac(red ? r - 1 : r, N - 1)}}{${frac(r, N)}}`, fl(v)),
      h: 'définition : $P_{R_2}(E)=\\frac{P(E\\cap R_2)}{P(R_2)}$, où $R_2$ : « la deuxième boule est rouge » ; $P(R_2)$ s’obtient par les probabilités totales',
      chk: chain(`c39_p(permutations('${'R'.repeat(r)}${'B'.repeat(b)}',2), lambda w: w[0]=='${red ? 'R' : 'B'}', lambda w: w[1]=='R')`) };
  } },

  { id: '39.G7', c: 39, l: 1, t: 'Événements indépendants : calculs', make() {
    const st = pick(['d', 'd', 'f']);
    const [a, b] = until(() => (st === 'd' ? [hund(pick(TENTHS)), hund(pick(TENTHS))] : [pick(FR5), pick(FR5)]), ([a, b]) => !same(a, b) && (st === 'f' || ndec(rmul(a, b)) <= 2));
    const P = p => wr(p, st), ab = rmul(a, b), I = 'c39_ind', ind = '$A$ et $B$ sont indépendants', t = pick([0, 0, 0, 1, 1, 2, 2, 3, 4]);
    if (t === 0) {
      const [what, v, A, B] = pick([['P_B(A)', a, 'w[0]', 'w[1]'], ['P_A(B)', b, 'w[1]', 'w[0]'], ['P_{\\overline{B}}(A)', a, 'w[0]', 'not w[1]'], ['P_{\\overline{A}}(B)', b, 'w[1]', 'not w[0]'],
        ['P_B(\\overline{A})', not(a), 'not w[0]', 'w[1]'], ['P_A(\\overline{B})', not(b), 'not w[1]', 'w[0]']]);
      return { q: `${ind}, $P(A)=${P(a)}$ et $P(B)=${P(b)}$ : $${what}$`, a: `$${P(v)}$`, h: 'pour des événements indépendants, conditionner par l’un (ou par son contraire) ne change pas la probabilité de l’autre',
        chk: chain(`c39_pw(${I}(${rpy(a)},${rpy(b)}), lambda w: ${A}, lambda w: ${B})`) };
    }
    if (t === 1) return { q: `${ind}, $P(A)=${P(a)}$ et $P(A\\cap B)=${P(ab)}$ : $P(B)$`, a: st === 'd' ? eqs(frac(P(ab), P(a)), P(b)) : `$${P(b)}$`, h: '$P(A\\cap B)=P(A)\\,P(B)$',
      chk: val(`c39_pw(${I}(${rpy(a)},ANS), lambda w: w[0] and w[1])-${rpy(ab)}`) };
    if (t === 2) {
      const u = rsub(radd(a, b), ab);
      return { q: `${ind}, $P(A)=${P(a)}$ et $P(A\\cup B)=${P(u)}$ : $P(B)$`, a: st === 'd' ? eqs(`\\frac{${P(u)}-${P(a)}}{1-${P(a)}}`, P(b)) : `$${P(b)}$`,
        h: 'passer aux contraires : $P(\\overline{A}\\cap\\overline{B})=P(\\overline{A})\\,P(\\overline{B})$, ou résoudre $P(A)+P(B)-P(A)\\,P(B)=P(A\\cup B)$',
        chk: val(`c39_pw(${I}(${rpy(a)},ANS), lambda w: w[0] or w[1])-${rpy(u)}`) };
    }
    if (t === 3) {
      const anb = rsub(a, ab);
      return { q: `${ind}, $P(A\\cap B)=${P(ab)}$ et $P(A\\cap\\overline{B})=${P(anb)}$ : $P(B)$`, a: st === 'd' ? eqs(frac(P(ab), `${P(ab)}+${P(anb)}`), P(b)) : `$${P(b)}$`,
        h: '$P(A)=P(A\\cap B)+P(A\\cap\\overline{B})$, puis $P(B)=P_A(B)=\\frac{P(A\\cap B)}{P(A)}$',
        chk: val(`c39_pw(${I}(${rpy(ab)}+${rpy(anb)},ANS), lambda w: w[0] and w[1])-${rpy(ab)}`) };
    }
    const cup = ri(0, 1) === 1, u = rsub(radd(a, b), ab);
    return { q: `${ind}, $P_B(A)=${P(a)}$ et $P_A(B)=${P(b)}$ : $${cup ? 'P(A\\cup B)' : 'P(A\\cap B)'}$`,
      a: cup ? eqs(`${P(a)}+${P(b)}-${P(a)}\\times ${P(b)}`, P(u)) : eqs(`${P(a)}\\times ${P(b)}`, P(ab)), h: 'par indépendance, $P_B(A)=P(A)$ et $P_A(B)=P(B)$',
      chk: chain(`c39_pw(${I}(${rpy(a)},${rpy(b)}), lambda w: w[0] ${cup ? 'or' : 'and'} w[1])`) };
  } },

  { id: '39.G8', c: 39, l: 1, t: 'Indépendants ou non ?', k: 'Les événements $A$ et $B$ sont-ils indépendants ?', make() {
    const yes = ri(0, 1) === 1, t = pick([0, 0, 0, 1, 1, 2, 2, 3, 4]), word = yes ? 'Oui' : 'Non', H = 'comparer $P(A\\cap B)$ et $P(A)\\,P(B)$';
    if (t === 0) {
      const st = pick(['d', 'd', 'f']), P = p => wr(p, st), v = pick([0, 0, 1, 2]);
      const J = (a, b, ab) => `c39_pw(c39_joint(${rpy(a)},${rpy(b)},${ab}), lambda w: w[0], lambda w: w[1])==${rpy(a)}`;
      const [a, b] = until(() => (st === 'd' ? [hund(pick(TENTHS)), hund(pick(TENTHS))] : [pick(FR5), pick(FR5)]), ([a, b]) => !same(a, b) && (st === 'f' || ndec(rmul(a, b)) <= 2));
      const ab = rmul(a, b), lo = rsub(radd(a, b), ONE), fits = x => x[0] > 0 && rcmp(x, lo) >= 0 && rcmp(x, a) <= 0 && rcmp(x, b) <= 0 && !same(x, ab);
      if (v === 2) {
        // P_A(B) is given: compare it with P(B), not with P(A)
        const cs = (st === 'd' ? TENTHS.map(hund) : FR5).filter(c => !same(c, b) && fits(rmul(a, c))), c = yes || !cs.length ? b : cs.some(x => same(x, a)) && ri(0, 1) ? a : pick(cs), ok = same(c, b);
        return { q: `$P(A)=${P(a)}$, $P(B)=${P(b)}$ et $P_A(B)=${P(c)}$`, a: ok ? 'Oui : $P_A(B)=P(B)$.' : 'Non : $P_A(B)\\neq P(B)$.', h: 'si $P(A)\\neq 0$ : $A$ et $B$ sont indépendants si et seulement si $P_A(B)=P(B)$',
          chk: { k: 'txt', f: `lambda ANS: c39_yes(ANS, ${J(a, b, `${rpy(a)}*${rpy(c)}`)})` } };
      }
      // P(A ∩ B): the product, or a value close to it that the data allow
      const near = (st === 'd' ? range(1, 99).map(hund) : [[1, 12], [1, 10], [1, 8], [1, 6], [1, 5], [1, 4], [3, 10], [1, 3], [3, 8], [2, 5], [1, 2], [3, 5]]).filter(x => fits(x) && Math.abs(x[0] / x[1] - ab[0] / ab[1]) <= 0.1);
      const x = yes || !near.length ? ab : pick(near), ok = same(x, ab), u = rsub(radd(a, b), x);
      if (v === 0 || (st === 'f' && u[1] > 30)) return { q: `$P(A)=${P(a)}$, $P(B)=${P(b)}$ et $P(A\\cap B)=${P(x)}$`,
        a: `${ok ? 'Oui' : 'Non'} : $P(A)\\,P(B)=${P(a)}\\times ${P(b)}=${P(ab)}${ok ? '=' : '\\neq '}P(A\\cap B)$.`, h: H, chk: { k: 'txt', f: `lambda ANS: c39_yes(ANS, ${J(a, b, rpy(x))})` } };
      return { q: `$P(A)=${P(a)}$, $P(B)=${P(b)}$ et $P(A\\cup B)=${P(u)}$`, a: `${ok ? 'Oui' : 'Non'} : $P(A\\cap B)=${P(a)}+${P(b)}-${P(u)}=${P(x)}$ ${ok ? 'et' : 'alors que'} $P(A)\\,P(B)=${P(ab)}$.`,
        h: '$P(A\\cap B)=P(A)+P(B)-P(A\\cup B)$, à comparer à $P(A)\\,P(B)$',
        chk: [{ k: 'txt', f: `lambda ANS: c39_yes(ANS, ${J(a, b, `${rpy(a)}+${rpy(b)}-${rpy(u)}`)})` }, { k: 'vals', f: `lambda ANS: [ANS[0]-(${rpy(a)}+${rpy(b)}-${rpy(u)}), ANS[1]-${rpy(a)}*${rpy(b)}]` }] };
    }
    const [intro, U, py, drawA, drawB, rule] = universe(t === 1 ? 3 : t === 2 ? 0 : t === 3 ? 2 : 1, true);
    // probabilities with small denominators; incompatible events are kept as a trap, but not too often
    const o = twoEvents(U, drawA, drawB, o => rule(o) && (o.nab * o.N === o.na * o.nb) === yes && (o.nab > 0 || ri(0, 3) === 0) && o.A.t !== o.B.t && fr(o.na, o.N)[1] <= 12 && fr(o.nb, o.N)[1] <= 12);
    const pA = fr(o.na, o.N), pB = fr(o.nb, o.N), pAB = fr(o.nab, o.N), pyA = `c39_p(${py}, lambda w: ${o.A.py})`, pyB = `c39_p(${py}, lambda w: ${o.B.py})`, pyAB = `c39_p(${py}, lambda w: (${o.A.py}) and (${o.B.py}))`;
    return { q: describe(intro, o), a: `${word} : $P(A\\cap B)=${fl(pAB)}$ ${yes ? 'et' : 'alors que'} $P(A)\\,P(B)=${fl(pA)}\\times ${fl(pB)}=${fl(rmul(pA, pB))}$.`, h: H,
      chk: [{ k: 'txt', f: `lambda ANS: c39_yes(ANS, ${pyAB}==${pyA}*${pyB})` }, { k: 'vals', f: `lambda ANS: [ANS[0]-${pyAB}, ANS[1]-${pyA}*${pyB}]` }] };
  } },

  { id: '39.G9', c: 39, l: 2, t: 'Évolution à deux états : relation, valeur, limite', k: 'Chaîne à deux états : répondre à la question posée.', make() {
    const cx = pick(EVOL), st = pick(['d', 'd', 'f']), t = pick([0, 1, 1, 2, 2]), P = p => wr(p, st);
    // a = P(1 -> 1), b = P(0 -> 1), different (otherwise the past does not matter)
    const [a, b] = until(() => (st === 'd' ? [hund(10 * ri(1, 9)), hund(10 * ri(1, 9))] : [pick(FR5), pick(FR5)]), ([a, b]) => !same(a, b) && (st === 'd' || a[1] === b[1] || (a[1] <= 4 && b[1] <= 4)));
    const rule = cx.rule(P(cx.out ? not(a) : a), P(b)), s = rsub(a, b), ra = rpy(a), rb = rpy(b);
    // (a - b) v + b with the positive term first
    const affine = v => { const m = P([Math.abs(s[0]), s[1]]) + (st === 'd' ? '\\,' : '') + v; return s[0] > 0 ? `${m}+${P(b)}` : `${P(b)}-${m}`; };
    const total = v => `${P(a)}${st === 'd' ? '\\,' : ''}${v}+${P(b)}${st === 'd' ? '\\,' : ''}(1-${v})`;
    if (t === 0) return { q: `${rule} ${cx.pn} Exprimer $p_{n+1}$ en fonction de $p_n$.`, a: `$p_{n+1}=${total('p_n')}=${affine('p_n')}$`,
      h: 'probabilités totales, en conditionnant par l’état à l’étape $n$ (probabilités $p_n$ et $1-p_n$)', chk: { k: 'txt', f: `lambda ANS: c39_rel(ANS, tex, ${ra}, ${rb})` } };
    if (t === 1) {
      const from = ri(0, 1), p1 = from ? a : b, v = radd(rmul(p1, a), rmul(not(p1), b));
      return { q: `${rule} ${cx.start[from]} ${cx.ask}`, a: eqs(`${P(p1)}\\times ${P(a)}+${P(not(p1))}\\times ${P(b)}`, ap(v, st)),
        h: 'probabilités totales : passer en revue les deux états possibles à l’étape intermédiaire', chk: chain(`c39_chain(${ra}, ${rb}, ${from}, 2)`) };
    }
    const v = rdiv(b, radd(not(a), b));
    return { q: `${rule} ${cx.pn} Limite de $(p_n)$ ?`, a: `${eqs(bayes(b, not(a), st), fl(v))}, solution de $\\ell=${affine('\\ell')}$`,
      h: 'probabilités totales : $p_{n+1}=\\alpha\\,p_n+\\beta$ ; la limite $\\ell$ vérifie $\\ell=\\alpha\\,\\ell+\\beta$',
      chk: [chain(`solve(${ra}*x+${rb}*(1-x)-x, x)[0]`), val(`c39_limit(${ra}, ${rb}, ANS)`)] };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
