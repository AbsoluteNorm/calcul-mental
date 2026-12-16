// Chapter 36 — Dénombrement (MPSI section "Dénombrement"; elementary counting usable in ECG): lists with
// repetition, lists of distinct elements and permutations, combinations, selections in two categories, anagrams,
// maps between finite sets, subsets under a constraint, cardinal of a union, lattice paths, rows and round tables.
// Same contract as js/gen.js: make() returns { q, a, h?, chk }; chk is read only by tools/verify_gen.py, where
// every count is recomputed by listing the objects one by one (helpers c36_* of tools/chk/ch36.py).
import { ri, pick, until, gcd } from '../gen.js';
import { binom, ent, sized } from './lib-proba.js';

const fact = n => (n < 2 ? 1 : n * fact(n - 1));
const prod = L => L.reduce((s, v) => s * v, 1);
// an integer as it is written in French: a thin space between the groups of three digits from 10 000 on
const num = v => (v >= 10000 ? String(v).replace(/\B(?=(\d{3})+$)/g, '\\,') : String(v));
// a chain of equal expressions ending with the value, consecutive duplicates removed: "$8\times 7\times 6=336$"
const eqs = (...parts) => `$${parts.map(p => (typeof p === 'number' ? num(p) : p)).filter((p, i, a) => !i || p !== a[i - 1]).join('=')}$`;
const pw = (n, p) => (p === 1 ? String(n) : `${n}^{${p}}`);
// n^p, evaluated up to 10 000 and left as a power beyond
const powAns = (n, p) => (n ** p <= 10000 ? eqs(pw(n, p), n ** p) : eqs(pw(n, p)));
const fall = (n, p) => Array.from({ length: p }, (_, i) => n - i);      // n, n-1, ..., n-p+1
const fallAns = (n, p) => eqs(fall(n, p).join('\\times '), prod(fall(n, p)));
const bin = (n, p) => `\\binom{${n}}{${p}}`;
const binAns = (n, p) => eqs(bin(n, p), binom(n, p));
const facAns = n => eqs(`${n}!`, fact(n));
const enumFr = L => (L.length < 2 ? L.join('') : `${L.slice(0, -1).join(', ')} et ${L[L.length - 1]}`);
const letters = n => enumFr('ABCDEF'.slice(0, n).split(''));
// every member of the displayed chain of equalities must be equal to the number found by enumeration
const chk = expr => ({ k: 'txt', f: `lambda ANS: c36_eq(ANS, tex, ${expr})` });
// n objects, p of them chosen without order, with a small coefficient: p or n - p is 2, 3 (or 4 when n <= 9)
function smallChoice(nmin, nmax) {
  const n = ri(nmin, nmax), k = until(() => ri(2, 4), k => 2 * k <= n && (k < 4 || n <= 9));
  return [n, ri(0, 3) === 0 && n - k > k ? n - k : k];
}

// selections in a population made of two categories (36.G4): a objects of the first, b of the second, p chosen
const TWO = [
  { intro: (a, b, p) => `Une urne contient $${a}$ boules rouges et $${b}$ vertes ; on en tire $${p}$.`, res: 'tirages',
    one: 'une rouge', many: 'rouges', mono: 'unicolores', mixed: 'bicolores' },
  { intro: (a, b, p) => `On forme un comité de $${p}$ personnes dans un groupe de $${a}$ femmes et $${b}$ hommes.`, res: 'comités',
    one: 'une femme', many: 'femmes', mono: 'formés de personnes du même sexe', mixed: 'mixtes (les deux sexes représentés)' },
  { intro: (a, b, p) => `Un lot contient $${a}$ pièces défectueuses et $${b}$ conformes ; on en prélève $${p}$.`, res: 'prélèvements',
    one: 'une défectueuse', many: 'défectueuses' },
  { intro: (a, b, p) => `D’un paquet de $${a}$ cartes rouges et $${b}$ noires, on tire $${p}$ cartes.`, res: 'mains',
    one: 'une carte rouge', many: 'cartes rouges', mono: 'd’une seule couleur', mixed: 'comportant les deux couleurs' },
  { intro: (a, b, p) => `On forme un groupe de $${p}$ personnes parmi $${a}$ ingénieurs et $${b}$ techniciens.`, res: 'groupes',
    one: 'un ingénieur', many: 'ingénieurs', mono: 'formés de personnes du même métier', mixed: 'où les deux métiers sont représentés' },
];

// ordinary French words without accents (36.G5): with and without repeated letters, at most 8 letters
const WORDS = ['CUBE', 'RANG', 'URNE', 'RARE', 'TEST', 'PAPA', 'MATHS', 'NOYAU', 'IMAGE', 'TRACE', 'SUITE', 'ANGLE', 'NORME', 'LIGNE', 'PIANO', 'ARBRE', 'SOMME',
  'TOTAL', 'TERRE', 'COLLE', 'PENTE', 'RADAR', 'TENTE', 'TASSE', 'BALLE', 'POMME', 'VILLE', 'MAMAN', 'ESSAI', 'PRISME', 'NOMBRE', 'RACINE', 'DROITE', 'TIRAGE', 'PARTIE',
  'COUPLE', 'COURBE', 'CALCUL', 'CERCLE', 'ANANAS', 'BANANE', 'BALLON', 'PAPIER', 'LETTRE', 'LIMITE', 'ENTIER', 'ESPACE', 'HASARD', 'ERREUR', 'INDICE',
  'SOMMET', 'CLASSE', 'TENNIS', 'CASSIS', 'COUCOU', 'BONBON', 'TOMATE', 'MATRICE', 'FACTEUR', 'FORMULE', 'PRODUIT', 'VECTEUR', 'ANALYSE', 'COLONNE', 'INCONNU',
  'ATTENTE', 'CHIFFRE', 'MINIMUM', 'MAXIMUM', 'PASSAGE', 'RAPPORT', 'ENTENTE', 'BARBARE', 'TANGENTE', 'ENSEMBLE', 'DIVISION', 'CHERCHER'];

// two overlapping groups in a population (36.G8): "<pop>, $a$ <A>, $b$ <B> et $c$ <both>. Combien <question> ?"
const GROUPS = [
  { pop: N => `Dans une classe de $${N}$ élèves`, A: 'étudient l’allemand', B: 'l’espagnol', both: 'les deux', none: 'aucune de ces deux langues',
    qBoth: 'étudient les deux', neither: 'n’étudient aucune de ces deux langues', atleast: 'étudient au moins une de ces deux langues', single: 'étudient une seule de ces deux langues' },
  { pop: N => `Dans un club de $${N}$ membres`, A: 'pratiquent le tennis', B: 'le badminton', both: 'les deux', none: 'aucun de ces deux sports',
    qBoth: 'pratiquent les deux', neither: 'ne pratiquent aucun de ces deux sports', atleast: 'pratiquent au moins un de ces deux sports', single: 'pratiquent un seul de ces deux sports' },
  { pop: N => `Sur $${N}$ foyers interrogés`, A: 'ont un chien', B: 'un chat', both: 'les deux', none: 'ni l’un ni l’autre',
    qBoth: 'ont un chien et un chat', neither: 'n’ont ni chien ni chat', atleast: 'ont au moins l’un des deux', single: 'ont l’un mais pas l’autre' },
  { pop: N => `Parmi $${N}$ personnes interrogées`, A: 'lisent la presse', B: 'écoutent la radio', both: 'font les deux', none: 'ne font ni l’un ni l’autre',
    qBoth: 'font les deux', neither: 'ne font ni l’un ni l’autre', atleast: 'font au moins l’un des deux', single: 'font l’un mais pas l’autre' },
];

const NAMES = [['Léa', 'Tom'], ['Inès', 'Paul'], ['Zoé', 'Marc'], ['Anna', 'Noé']];

export const FAMILIES = [
  { id: '36.G1', c: 36, l: 1, t: 'Principe multiplicatif, listes avec répétition : $n^p$', make() {
    const t = ri(0, 7);
    // n possibilities at each of the p steps, a result between 16 and cap
    const np = (ns, pmin, pmax, cap = 10000) => until(() => [pick(ns), ri(pmin, pmax)], ([n, p]) => n ** p >= 16 && n ** p <= cap);
    const lists = (n, p) => chk(`c36_n(product(range(${n}),repeat=${p}))`);
    const h = 'les mêmes possibilités à chaque étape : on les multiplie entre elles, autant de fois qu’il y a d’étapes';
    if (t === 0) {
      const [n, p] = np([4, 5, 6, 8, 9, 10], 2, 4);
      return { q: `Un cadenas à code comporte $${p}$ molettes portant chacune les chiffres de $${n === 10 ? 0 : 1}$ à $${n === 10 ? 9 : n}$. Nombre de codes possibles ?`, a: powAns(n, p), h, chk: lists(n, p) };
    }
    if (t === 1) {
      const [n, p] = np([2, 3, 3, 4, 4, 5], 2, 9, 5000);
      return { q: `Nombre de mots de $${p}$ lettres, ayant un sens ou non, écrits avec les seules lettres ${letters(n)} (répétitions permises)`, a: powAns(n, p), h, chk: lists(n, p) };
    }
    if (t === 2) {
      const [n, p] = np([3, 4, 5, 6, 7, 8, 9, 10], 2, 4);
      return { q: `On tire $${p}$ fois de suite, avec remise, une boule d’une urne de $${n}$ boules numérotées. Nombre de suites de numéros possibles ?`, a: powAns(n, p), h, chk: lists(n, p) };
    }
    if (t === 3) {
      if (ri(0, 2) === 0) { const p = ri(4, 10); return { q: `On lance $${p}$ fois de suite une pièce. Nombre de résultats possibles (suites de « pile » et de « face ») ?`, a: powAns(2, p), h, chk: lists(2, p) }; }
      const [n, p] = np([4, 6, 6, 8], 2, 4);
      return { q: `On lance $${p}$ fois de suite un dé à $${n}$ faces. Nombre de résultats possibles (suites des numéros obtenus) ?`, a: powAns(n, p), h, chk: lists(n, p) };
    }
    if (t === 4) {
      // p distinct objects choose each one of n destinations: n^p, not p^n
      const [n, p] = until(() => np([2, 3, 4, 5, 6], 2, 6, 5000), ([n, p]) => n !== p);
      const [q, hh] = pick([
        [`Nombre de façons de poster $${p}$ lettres différentes dans $${n}$ boîtes aux lettres (une boîte peut en recevoir plusieurs)`, 'c’est chaque lettre qui choisit sa boîte : (nombre de boîtes) puissance (nombre de lettres)'],
        [`Nombre de façons de colorier $${p}$ cases numérotées de $1$ à $${p}$, chacune avec l’une des $${n}$ couleurs disponibles`, 'c’est chaque case qui choisit sa couleur : (nombre de couleurs) puissance (nombre de cases)'],
        [`$${p}$ personnes montent dans un ascenseur qui dessert $${n}$ étages ; chacune choisit son étage de sortie. Nombre de possibilités ?`, 'c’est chaque personne qui choisit son étage : (nombre d’étages) puissance (nombre de personnes)'],
      ]);
      return { q, a: powAns(n, p), h: hh, chk: lists(n, p) };
    }
    if (t === 5) {
      if (ri(0, 2) === 0) { const p = ri(4, 10); return { q: `Un questionnaire comporte $${p}$ affirmations ; à chacune on répond « vrai » ou « faux ». Nombre de façons de le remplir ?`, a: powAns(2, p), h, chk: lists(2, p) }; }
      const [n, p] = np([3, 4, 5], 3, 7, 5000);
      return { q: `Un QCM comporte $${p}$ questions ; à chacune on coche une seule des $${n}$ réponses proposées. Nombre de façons de le remplir ?`, a: powAns(n, p), h, chk: lists(n, p) };
    }
    if (t === 6) {
      // multiplication principle with different numbers of possibilities
      const hm = 'principe multiplicatif : multiplier les nombres de possibilités de chaque étape';
      if (ri(0, 2) === 0) {
        const [L, r, s] = until(() => [ri(2, 5), ri(1, 2), ri(1, 3)], ([L, r, s]) => r + s >= 3 && L ** r * 10 ** s <= 10000);
        const q = `Nombre de mots de passe formés ${r === 1 ? 'd’une lettre prise' : `de $${r}$ lettres prises`} parmi ${letters(L)}, ${r === 1 ? 'suivie' : 'suivies'} ${s === 1 ? 'd’un chiffre' : `de $${s}$ chiffres`} de $0$ à $9$ (répétitions permises)`;
        return { q, a: eqs(`${pw(L, r)}\\times ${pw(10, s)}`, L ** r * 10 ** s), h: hm, chk: chk(`c36_n(product(*([range(${L})]*${r}+[range(10)]*${s})))`) };
      }
      const [a, b, c] = until(() => [ri(2, 5), ri(2, 6), ri(2, 4)], ([a, b, c]) => new Set([a, b, c]).size > 1 && a * b * c >= 12);
      const q = ri(0, 1) ? `La carte propose $${a}$ entrées, $${b}$ plats et $${c}$ desserts. Nombre de menus formés d’une entrée, d’un plat et d’un dessert ?`
        : `On choisit une chemise parmi $${a}$, un pantalon parmi $${b}$ et une paire de chaussures parmi $${c}$. Nombre de tenues possibles ?`;
      return { q, a: eqs(`${a}\\times ${b}\\times ${c}`, a * b * c), h: hm, chk: chk(`c36_n(product(range(${a}),range(${b}),range(${c})))`) };
    }
    // integers with exactly p digits: the first digit is not 0
    const p = ri(2, 4), hd = 'compter les possibilités chiffre par chiffre : le premier chiffre ne peut pas être $0$';
    const [cond, a, pred] = pick([
      ['', eqs(`9\\times ${pw(10, p - 1)}`, 9 * 10 ** (p - 1)), 'True'],
      [', tous impairs', powAns(5, p), 'all(v%2==1 for v in d)'],
      [', tous pairs', eqs(`4\\times ${pw(5, p - 1)}`, 4 * 5 ** (p - 1)), 'all(v%2==0 for v in d)'],
      [', tous non nuls', powAns(9, p), 'all(v!=0 for v in d)'],
      [', tous pris parmi $1$, $2$ et $3$', powAns(3, p), 'all(v in (1,2,3) for v in d)'],
    ]);
    return { q: `Nombre d’entiers naturels qui s’écrivent avec exactement $${p}$ chiffres${cond}`, a, h: hd, chk: chk(`c36_digits(${p},lambda d: ${pred})`) };
  } },

  { id: '36.G2', c: 36, l: 1, t: 'Listes d’éléments distincts, permutations', make() {
    const t = ri(0, 6);
    const ord = (n, p) => chk(`c36_n(permutations(range(${n}),${p}))`);
    const h = 'liste ordonnée sans répétition : une possibilité de moins à chaque nouveau choix';
    // n objects, p of them in a row, a product that stays easy
    const np = (nmin, nmax, pmin, pmax) => until(() => [ri(nmin, nmax), ri(pmin, pmax)], ([n, p]) => p <= n && (p <= 3 || n <= 8 || n === 10));
    if (t === 0) { const n = ri(5, 12); return { q: `$${n}$ coureurs disputent une course sans ex æquo. Nombre de podiums possibles (premier, deuxième, troisième) ?`, a: fallAns(n, 3), h, chk: ord(n, 3) }; }
    if (t === 1) {
      if (ri(0, 1)) { const n = ri(5, 12); return { q: `Une association de $${n}$ membres élit un président, un trésorier et un secrétaire (sans cumul). Nombre de bureaux possibles ?`, a: fallAns(n, 3), h, chk: ord(n, 3) }; }
      const n = ri(8, 30);
      return { q: `Une classe de $${n}$ élèves élit un délégué et un suppléant (deux élèves différents). Nombre de résultats possibles ?`, a: fallAns(n, 2), h, chk: ord(n, 2) };
    }
    if (t === 2) {
      const [n, p] = np(5, 10, 2, 4);
      return { q: `On tire successivement, sans remise, $${p}$ boules d’une urne de $${n}$ boules numérotées. Nombre de tirages possibles (l’ordre compte) ?`, a: fallAns(n, p), h, chk: ord(n, p) };
    }
    if (t === 3) {
      const n = ri(4, 7);
      const q = pick([`Nombre de façons de ranger côte à côte $${n}$ livres différents sur une étagère`, `Nombre d’ordres de passage possibles pour $${n}$ candidats à un oral`,
        `Nombre de classements finals possibles, sans ex æquo, d’un tournoi à $${n}$ équipes`, `Nombre de façons de répartir $${n}$ tâches différentes entre $${n}$ personnes, une tâche par personne`]);
      return { q, a: facAns(n), h: 'ordonner des objets tous différents : la factorielle de leur nombre', chk: ord(n, n) };
    }
    if (t === 4) {
      if (ri(0, 1)) { const p = ri(2, 4); return { q: `Nombre de codes formés de $${p}$ chiffres de $0$ à $9$, tous différents`, a: fallAns(10, p), h, chk: ord(10, p) }; }
      const [n, p] = until(() => np(4, 6, 2, 4), ([n, p]) => p < n);
      return { q: `Nombre de mots de $${p}$ lettres toutes différentes, ayant un sens ou non, écrits avec les lettres ${letters(n)}`, a: fallAns(n, p), h, chk: ord(n, p) };
    }
    if (t === 5) {
      // p persons on n > p seats: the persons choose, n(n-1)...(n-p+1) and not p!
      const [n, p] = until(() => [ri(4, 8), ri(2, 4)], ([n, p]) => p < n && (p <= 3 || n <= 7));
      const q = ri(0, 1) ? `Nombre de façons d’asseoir $${p}$ personnes sur une rangée de $${n}$ chaises (une personne au plus par chaise)`
        : `Nombre de façons de garer $${p}$ voitures différentes sur un parking de $${n}$ places numérotées`;
      return { q, a: fallAns(n, p), h: 'l’un après l’autre, chacun choisit sa place : une place libre de moins à chaque fois', chk: ord(n, p) };
    }
    const [n, p] = np(6, 11, 2, 4);
    const q = ri(0, 1) ? `Parmi ses $${n}$ joueurs, un entraîneur désigne $${p}$ tireurs de penalty et fixe leur ordre de passage. Nombre de possibilités ?`
      : `Un jury attribue $${p}$ prix différents à $${p}$ des $${n}$ films en compétition (un prix au plus par film). Nombre de palmarès possibles ?`;
    return { q, a: fallAns(n, p), h, chk: ord(n, p) };
  } },

  { id: '36.G3', c: 36, l: 1, t: 'Choix simultanés, sans ordre : $\\binom{n}{p}$', make() {
    const t = ri(0, 8);
    const sub = (n, p) => chk(`c36_n(combinations(range(${n}),${p}))`);
    const h = (n, p) => `l’ordre ne compte pas : $\\binom{n}{p}=\\frac{n(n-1)\\cdots(n-p+1)}{p!}$${2 * p > n ? ', et $\\binom{n}{p}=\\binom{n}{n-p}$' : ''}`;
    const ans = (q, n, p) => ({ q, a: binAns(n, p), h: h(n, p), chk: sub(n, p) });
    if (t === 0) { const [n, p] = smallChoice(5, 12); return ans(`Un club de $${n}$ membres désigne $${p}$ représentants, sans leur attribuer de rôle. Nombre de délégations possibles ?`, n, p); }
    if (t === 1) { const [n, p] = smallChoice(5, 10); return ans(`On tire simultanément $${p}$ boules d’une urne de $${n}$ boules numérotées. Nombre de tirages possibles ?`, n, p); }
    if (t === 2) { const n = ri(4, 20); return ans(`$${n}$ personnes se saluent : chacune serre une fois la main de chacune des autres. Nombre de poignées de main échangées ?`, n, 2); }
    if (t === 3) { const n = ri(4, 20); return ans(`Dans un tournoi, chacune des $${n}$ équipes rencontre une fois, et une seule, chacune des autres. Nombre de matchs ?`, n, 2); }
    if (t === 4) {
      const [what, p, n] = pick([['cordes joignant deux de ces points', 2, ri(5, 12)], ['triangles ayant pour sommets trois de ces points', 3, ri(5, 10)],
        ['triangles ayant pour sommets trois de ces points', 3, ri(5, 10)], ['quadrilatères convexes ayant pour sommets quatre de ces points', 4, ri(5, 9)]]);
      return ans(`On place $${n}$ points distincts sur un cercle. Nombre de ${what} ?`, n, p);
    }
    if (t === 5) {
      const n = ri(5, 12);
      return { q: `Nombre de diagonales d’un polygone convexe à $${n}$ côtés`, a: eqs(`${bin(n, 2)}-${n}`, n * (n - 3) / 2), h: 'toutes les paires de sommets, moins les côtés ; ou bien $\\frac{n(n-3)}{2}$',
        chk: chk(`c36_n(c for c in combinations(range(${n}),2) if (c[1]-c[0])%${n} not in (1,${n - 1}))`) };
    }
    if (t === 6) { const [n, p] = smallChoice(5, 10); return ans(`Un sujet propose $${n}$ exercices ; le candidat doit en traiter $${p}$, au choix. Nombre de choix possibles ?`, n, p); }
    if (t === 7) {
      // strictly increasing lists are subsets
      const p = pick([2, 3, 3]), n = p === 2 ? ri(5, 15) : ri(5, 10), v = ['a', 'b', 'c'].slice(0, p);
      return { q: `Nombre de ${p === 2 ? 'couples' : 'triplets'} $(${v.join(',')})$ d’entiers tels que $1\\leqslant ${v.join('<')}\\leqslant ${n}$`, a: binAns(n, p), h: 'une liste strictement croissante est déterminée par l’ensemble de ses éléments',
        chk: chk(`c36_n(u for u in product(range(1,${n + 1}),repeat=${p}) if all(u[i]<u[i+1] for i in range(${p - 1})))`) };
    }
    const [n, p] = smallChoice(5, 12);
    return ans(`Nombre de parties à $${p}$ éléments d’un ensemble à $${n}$ éléments`, n, p);
  } },

  { id: '36.G4', c: 36, l: 2, t: 'Deux catégories : « exactement », « au moins un »', k: 'Les choix sont simultanés (sans ordre) et les objets tous discernables. Donner le nombre demandé.', make() {
    const C = pick(TWO), s = pick(C.mixed ? [0, 0, 0, 1, 1, 2, 3, 4] : [0, 0, 1, 1, 2]);
    // a objects of the first category, b of the second, p chosen, k of the first category (case "exactly")
    const [a, b, p, k] = until(() => { const p = ri(2, 4); return [ri(3, 6), ri(3, 6), p, ri(1, p - 1)]; }, ([a, b, p, k]) => {
      if (a + b > (p === 4 ? 10 : 12)) return false;
      if (s === 0) return p >= 3 && k < a && p - k < b;
      if (s === 3) return p >= 3 && p <= Math.min(a, b);
      return s === 4 ? p < Math.min(a, b) : p <= b;   // s = 4: no binomial equal to 1
    });
    const T = binom(a + b, p), x = binom(a, p), y = binom(b, p), sel = pred => chk(`c36_sel(${a},${b},${p},lambda r: ${pred})`);
    const q = what => `${C.intro(a, b, p)} Nombre de ${C.res} ${what} ?`;
    if (s === 0) return { q: q(`avec exactement ${k === 1 ? C.one : `$${k}$ ${C.many}`}`), a: eqs(`${bin(a, k)}\\times ${bin(b, p - k)}`, `${binom(a, k)}\\times ${binom(b, p - k)}`, binom(a, k) * binom(b, p - k)),
      h: 'choisir séparément dans chacune des deux catégories, puis multiplier', chk: sel(`r==${k}`) };
    if (s === 1) return { q: q(`avec au moins ${C.one}`), a: eqs(`${bin(a + b, p)}-${bin(b, p)}`, `${T}-${y}`, T - y),
      h: 'passer au complémentaire : retirer du total les cas où il n’y en a aucun', chk: sel('r>=1') };
    if (s === 2) return { q: q(`avec au plus ${C.one}`), a: eqs(`${bin(b, p)}+${a}\\times ${p === 2 ? b : bin(b, p - 1)}`, `${y}+${a * binom(b, p - 1)}`, y + a * binom(b, p - 1)),
      h: '« au plus un » : aucun ou exactement un, deux cas disjoints que l’on additionne', chk: sel('r<=1') };
    if (s === 3) return { q: q(C.mixed), a: eqs(`${bin(a + b, p)}-${bin(a, p)}-${bin(b, p)}`, `${T}-${x}-${y}`, T - x - y),
      h: 'passer au complémentaire : retirer du total les cas où une seule catégorie est représentée', chk: sel(`0<r<${p}`) };
    return { q: q(C.mono), a: eqs(`${bin(a, p)}+${bin(b, p)}`, `${x}+${y}`, x + y), h: 'tout dans une catégorie ou tout dans l’autre : deux cas disjoints que l’on additionne', chk: sel(`r in (0,${p})`) };
  } },

  { id: '36.G5', c: 36, l: 1, t: 'Anagrammes d’un mot', k: 'Donner le nombre d’anagrammes du mot : les mots, ayant un sens ou non, obtenus en permutant ses lettres (lui-même compris).', make() {
    const w = pick(WORDS), n = w.length, count = {};
    for (const ch of w) count[ch] = (count[ch] || 0) + 1;
    const m = Object.values(count).filter(v => v > 1).sort((u, v) => v - u), v = fact(n) / prod(m.map(fact));
    return { q: `« ${w} »`, a: m.length ? eqs(`\\frac{${n}!}{${m.map(k => `${k}!`).join('\\times ')}}`, v) : facAns(n),
      h: 'factorielle du nombre de lettres ; si des lettres se répètent, diviser par la factorielle du nombre d’exemplaires de chacune', chk: chk(`len(set(permutations('${w}')))`) };
  } },

  { id: '36.G6', c: 36, l: 1, t: 'Applications, injections, bijections, couples', make() {
    const t = pick([0, 0, 1, 1, 2, 3, 3, 4]);
    // the maps from a set with n elements to a set with p elements, listed as n-tuples of images
    const maps = (n, p, cond) => chk(`c36_n(f for f in product(range(${p}),repeat=${n})${cond ? ` if ${cond}` : ''})`);
    const EF = (n, p) => `$\\Card E=${n}$ et $\\Card F=${p}$.`;
    if (t === 0) {
      const [n, p] = until(() => [ri(2, 5), ri(2, 6)], ([n, p]) => n !== p && p ** n >= 8 && p ** n <= 5000);
      return { q: `${EF(n, p)} Nombre d’applications de $E$ dans $F$ ?`, a: powAns(p, n), h: 'chaque élément de $E$ choisit son image dans $F$ : $(\\Card F)^{\\Card E}$', chk: maps(n, p) };
    }
    if (t === 1) {
      const [n, p] = until(() => [ri(2, 4), ri(3, 8)], ([n, p]) => n < p && (n <= 3 || p <= 7));
      return { q: `${EF(n, p)} Nombre d’applications injectives de $E$ dans $F$ ?`, a: fallAns(p, n), h: 'des images deux à deux distinctes : une possibilité de moins à chaque nouvel élément de $E$', chk: maps(n, p, `len(set(f))==${n}`) };
    }
    if (t === 2) {
      const n = ri(3, 7), v = ri(0, 2), inj = maps(n, n, `len(set(f))==${n}`);
      if (v === 0) return { q: `$\\Card E=\\Card F=${n}$. Nombre de bijections de $E$ dans $F$ ?`, a: facAns(n), h: 'entre deux ensembles de même cardinal $n$, il y a $n!$ bijections', chk: inj };
      if (v === 1) return { q: `$\\Card E=${n}$. Nombre de permutations de $E$ (bijections de $E$ dans $E$) ?`, a: facAns(n), h: 'un ensemble à $n$ éléments a $n!$ permutations', chk: inj };
      return { q: `$\\Card E=\\Card F=${n}$. Nombre d’applications injectives de $E$ dans $F$ ?`, a: facAns(n), h: 'entre deux ensembles finis de même cardinal, les injections sont les bijections', chk: inj };
    }
    if (t === 3) {
      const n = ri(4, 12), v = ri(0, 4);
      if (v === 0) return { q: `$\\Card E=${n}$. Nombre de couples $(x,y)$ d’éléments de $E$ ?`, a: powAns(n, 2), h: 'dans un couple, l’ordre compte et $x=y$ est permis', chk: maps(2, n) };
      if (v === 1) return { q: `$\\Card E=${n}$. Nombre de couples $(x,y)$ d’éléments de $E$ tels que $x\\neq y$ ?`, a: fallAns(n, 2), h: 'dans un couple, l’ordre compte : choisir $x$, puis $y$ parmi les autres', chk: maps(2, n, 'f[0]!=f[1]') };
      if (v === 2) return { q: `$\\Card E=${n}$. Nombre de paires $\\{x,y\\}$ d’éléments distincts de $E$ ?`, a: binAns(n, 2), h: 'une paire est une partie à deux éléments : l’ordre ne compte pas', chk: chk(`len(set(frozenset(f) for f in product(range(${n}),repeat=2) if f[0]!=f[1]))`) };
      if (v === 3) {
        // cartesian product of two different sets
        const [c, d] = until(() => [ri(3, 9), ri(3, 12)], ([c, d]) => c !== d);
        return { q: `${EF(c, d)} Nombre de couples $(x,y)$ tels que $x\\in E$ et $y\\in F$ ?`, a: eqs(`${c}\\times ${d}`, c * d), h: 'c’est le cardinal du produit cartésien $E\\times F$ : choisir $x$, puis $y$', chk: chk(`c36_n(product(range(${c}),range(${d})))`) };
      }
      const m = ri(4, 10);
      return { q: `$\\Card E=${m}$. Nombre de triplets $(x,y,z)$ d’éléments de $E$ deux à deux distincts ?`, a: fallAns(m, 3), h: 'l’ordre compte : choisir $x$, puis $y$, puis $z$ parmi ceux qui restent', chk: maps(3, m, 'len(set(f))==3') };
    }
    const [n, p] = until(() => [ri(3, 5), ri(2, 5)], ([n, p]) => n !== p && p ** (n - 1) >= 8 && p ** (n - 1) <= 1000);
    return { q: `${EF(n, p)} On fixe $a\\in E$ et $b\\in F$. Nombre d’applications $f$ de $E$ dans $F$ telles que $f(a)=b$ ?`, a: powAns(p, n - 1), h: 'l’image de $a$ est imposée ; chacun des autres éléments de $E$ choisit librement la sienne', chk: maps(n, p, 'f[0]==0') };
  } },

  { id: '36.G7', c: 36, l: 1, t: 'Parties d’un ensemble sous contrainte', make() {
    const t = ri(0, 10), n = t === 5 || t === 6 ? ri(6, 10) : ri(5, 10), [a, b] = until(() => [ri(1, n), ri(1, n)], ([a, b]) => a < b);
    const parts = pred => chk(`c36_parts(${n},lambda S: ${pred})`);
    const q = what => `$E=${ent(1, n)}$. Nombre de parties de $E$ ${what} ?`;
    const half = 'chaque élément est pris ou non : $2^n$ parties ; un élément dont le sort est imposé ne laisse plus de choix';
    if (t === 0) return { q: `$E=${ent(1, n)}$. Nombre de parties non vides de $E$ ?`, a: eqs(`${pw(2, n)}-1`, 2 ** n - 1), h: 'chaque élément est pris ou non, puis on retire la partie vide', chk: parts('len(S)>0') };
    if (t === 1) return { q: q(`contenant $${a}$`), a: powAns(2, n - 1), h: half, chk: parts(`${a} in S`) };
    if (t === 2) {
      const [what, pred] = pick([[`contenant $${a}$ et $${b}$`, `${a} in S and ${b} in S`], ri(0, 1) ? [`contenant $${a}$ mais pas $${b}$`, `${a} in S and ${b} not in S`] : [`contenant $${b}$ mais pas $${a}$`, `${b} in S and ${a} not in S`], [`ne contenant ni $${a}$ ni $${b}$`, `${a} not in S and ${b} not in S`]]);
      return { q: q(what), a: powAns(2, n - 2), h: half, chk: parts(pred) };
    }
    if (t === 3) return { q: q(`contenant au moins l’un des deux entiers $${a}$ et $${b}$`), a: eqs(`${pw(2, n)}-${pw(2, n - 2)}`, 2 ** n - 2 ** (n - 2)), h: 'passer au complémentaire : retirer les parties qui ne contiennent ni l’un ni l’autre', chk: parts(`${a} in S or ${b} in S`) };
    if (t === 4) {
      const even = ri(0, 1);
      return { q: q(`de cardinal ${even ? 'pair' : 'impair'}`), a: powAns(2, n - 1), h: 'il y a autant de parties de cardinal pair que de cardinal impair, car $\\sum_k(-1)^k\\binom{n}{k}=(1-1)^n=0$', chk: parts(`len(S)%2==${even ? 0 : 1}`) };
    }
    if (t === 5 || t === 6) {
      const inside = t === 5, p = inside ? ri(3, 4) : ri(2, 4);
      return { q: q(`à $${p}$ éléments ${inside ? 'contenant' : 'ne contenant pas'} $${a}$`), a: inside ? binAns(n - 1, p - 1) : binAns(n - 1, p),
        h: inside ? 'l’élément imposé est déjà pris : il reste à choisir les autres parmi les éléments restants' : 'tout se passe comme si l’élément interdit n’existait pas', chk: parts(`len(S)==${p} and ${a} ${inside ? '' : 'not '}in S`) };
    }
    if (t === 7) {
      if (ri(0, 1)) { const m = ri(3, n - 1); return { q: q(`dont le plus grand élément est $${m}$`), a: powAns(2, m - 1), h: 'le plus grand élément est pris, les plus grands que lui sont exclus, les plus petits sont libres', chk: parts(`len(S)>0 and max(S)==${m}`) }; }
      const m = ri(2, n - 3);
      return { q: q(`dont le plus petit élément est $${m}$`), a: powAns(2, n - m), h: 'le plus petit élément est pris, les plus petits que lui sont exclus, les plus grands sont libres', chk: parts(`len(S)>0 and min(S)==${m}`) };
    }
    if (t === 8) {
      const even = ri(0, 1), free = even ? Math.ceil(n / 2) : Math.floor(n / 2);
      return { q: q(`ne contenant aucun entier ${even ? 'pair' : 'impair'}`), a: powAns(2, free), h: `ce sont les parties de l’ensemble des entiers ${even ? 'impairs' : 'pairs'} de $E$`, chk: parts(`all(v%2==${even ? 1 : 0} for v in S)`) };
    }
    if (t === 9) return { q: q('ayant au moins deux éléments'), a: eqs(`${pw(2, n)}-${n}-1`, 2 ** n - n - 1), h: 'retirer du total la partie vide et les singletons', chk: parts('len(S)>=2') };
    return { q: q('ayant au plus deux éléments'), a: eqs(`1+${n}+${bin(n, 2)}`, 1 + n + binom(n, 2)), h: 'la partie vide, les singletons, les paires : trois cas disjoints', chk: parts('len(S)<=2') };
  } },

  { id: '36.G8', c: 36, l: 1, t: 'Cardinal d’une réunion, « ni… ni… »', make() {
    const t = pick([0, 1, 1, 2]);
    const hu = '$\\Card(A\\cup B)=\\Card A+\\Card B-\\Card(A\\cap B)$';
    if (t === 0) {
      // two finite sets given by three cardinals
      const a = ri(6, 20), b = ri(5, 18), c = ri(2, Math.min(a, b) - 2), u = a + b - c, v = ri(0, 4), N = u + ri(3, 12);
      if (v === 0) return { q: `$\\Card A=${a}$, $\\Card B=${b}$ et $\\Card(A\\cap B)=${c}$ : $\\Card(A\\cup B)$`, a: eqs(`${a}+${b}-${c}`, u), h: hu, chk: chk(`c36_two(${u},${a},${b},${c})[0]`) };
      if (v === 1) return { q: `$\\Card A=${a}$, $\\Card B=${b}$ et $\\Card(A\\cup B)=${u}$ : $\\Card(A\\cap B)$`, a: eqs(`${a}+${b}-${u}`, c), h: hu, chk: chk(`[i for i in range(${Math.min(a, b) + 1}) if c36_two(${a + b},${a},${b},i)[0]==${u}][0]`) };
      if (v === 2) return { q: `$\\Card A=${a}$, $\\Card(A\\cap B)=${c}$ et $\\Card(A\\cup B)=${u}$ : $\\Card B$`, a: eqs(`${u}-${a}+${c}`, b), h: hu, chk: chk(`[i for i in range(${c},${u + 1}) if c36_two(${a}+i,${a},i,${c})[0]==${u}][0]`) };
      if (v === 3) return { q: `$A$ et $B$ sont deux parties de $E$ ; $\\Card E=${N}$, $\\Card A=${a}$, $\\Card B=${b}$, $\\Card(A\\cap B)=${c}$. Combien d’éléments de $E$ ne sont ni dans $A$ ni dans $B$ ?`, a: eqs(`${N}-(${a}+${b}-${c})`, N - u),
        h: 'ce sont les éléments hors de $A\\cup B$ : retirer $\\Card(A\\cup B)$ du total', chk: chk(`c36_two(${N},${a},${b},${c})[1]`) };
      return { q: `$\\Card A=${a}$, $\\Card B=${b}$ et $\\Card(A\\cap B)=${c}$. Nombre d’éléments qui appartiennent à un seul des deux ensembles $A$ et $B$ ?`, a: eqs(`${a}+${b}-2\\times ${c}`, a + b - 2 * c),
        h: 'dans $\\Card A+\\Card B$, les éléments communs sont comptés deux fois : il faut les retirer deux fois', chk: chk(`c36_two(${u},${a},${b},${c})[2]`) };
    }
    if (t === 1) {
      // a population, two overlapping groups
      const G = pick(GROUPS), c = ri(2, 8), a = c + ri(3, 12), b = c + ri(3, 12), d = ri(2, 9), N = a + b - c + d, v = ri(0, 3);
      const data = `${G.pop(N)}, $${a}$ ${G.A}, $${b}$ ${G.B}`;
      if (v === 0) return { q: `${data} et $${c}$ ${G.both}. Combien ${G.neither} ?`, a: eqs(`${N}-(${a}+${b}-${c})`, d), h: 'compter d’abord ceux qui sont dans au moins un des deux groupes, puis passer au complémentaire', chk: chk(`c36_two(${N},${a},${b},${c})[1]`) };
      if (v === 1) return { q: `${data} et $${c}$ ${G.both}. Combien ${G.atleast} ?`, a: eqs(`${a}+${b}-${c}`, a + b - c), h: 'additionner les deux effectifs, puis retirer ceux qui ont été comptés deux fois', chk: chk(`c36_two(${N},${a},${b},${c})[0]`) };
      if (v === 2) return { q: `${data} et $${c}$ ${G.both}. Combien ${G.single} ?`, a: eqs(`${a}+${b}-2\\times ${c}`, a + b - 2 * c), h: 'dans la somme des deux effectifs, ceux qui sont dans les deux groupes sont comptés deux fois : les retirer deux fois', chk: chk(`c36_two(${N},${a},${b},${c})[2]`) };
      return { q: `${data} et $${d}$ ${G.none}. Combien ${G.qBoth} ?`, a: eqs(`${a}+${b}-(${N}-${d})`, c), h: 'ceux qui sont dans au moins un des deux groupes se comptent par complémentaire ; les comparer à la somme des deux effectifs',
        chk: chk(`[i for i in range(${Math.max(0, a + b - N)},${Math.min(a, b) + 1}) if c36_two(${N},${a},${b},i)[1]==${d}][0]`) };
    }
    // integers up to N divisible by u or by v
    const [u, v] = pick([[2, 3], [2, 5], [3, 5], [3, 4], [2, 7], [4, 6], [6, 9], [4, 10], [6, 10], [3, 7]]), N = pick([30, 40, 50, 60, 90, 100, 120]), l = u * v / gcd(u, v);
    const A = Math.floor(N / u), B = Math.floor(N / v), I = Math.floor(N / l), hi = 'compter les multiples de chacun, puis retirer ceux qui sont comptés deux fois : les multiples du PPCM', w = ri(0, 3);
    if (w === 0) return { q: `Nombre d’entiers de $1$ à $${N}$ qui ne sont divisibles ni par $${u}$ ni par $${v}$`, a: eqs(`${N}-(${A}+${B}-${I})`, N - (A + B - I)), h: `${hi} ; puis passer au complémentaire`, chk: chk(`c36_n(m for m in range(1,${N + 1}) if m%${u}!=0 and m%${v}!=0)`) };
    if (w === 1) {
      const [x, y, X] = ri(0, 1) ? [u, v, A] : [v, u, B];
      return { q: `Nombre d’entiers de $1$ à $${N}$ divisibles par $${x}$ mais pas par $${y}$`, a: eqs(`${X}-${I}`, X - I), h: 'retirer des multiples du premier ceux qui sont aussi multiples du second : les multiples du PPCM', chk: chk(`c36_n(m for m in range(1,${N + 1}) if m%${x}==0 and m%${y}!=0)`) };
    }
    return { q: `Nombre d’entiers de $1$ à $${N}$ divisibles par $${u}$ ou par $${v}$`, a: eqs(`${A}+${B}-${I}`, A + B - I), h: hi, chk: chk(`c36_n(m for m in range(1,${N + 1}) if m%${u}==0 or m%${v}==0)`) };
  } },

  { id: '36.G9', c: 36, l: 2, t: 'Chemins d’un quadrillage', k: 'Sur un quadrillage, on se déplace par pas d’une unité, vers la droite ou vers le haut. Donner le nombre de chemins.', make() {
    const t = pick([0, 1, 1, 1, 2, 2]);
    if (t === 0) {
      const [x, y, dx, dy] = until(() => [ri(0, 3), ri(0, 3), ri(2, 5), ri(2, 5)], ([x, y, dx, dy]) => x + y > 0 && dx + dy <= 8);
      return { q: `De $A(${x},${y})$ à $B(${x + dx},${y + dy})$`, a: binAns(dx + dy, dx), h: 'compter les pas vers la droite et les pas vers le haut, puis choisir la place des uns parmi tous les pas', chk: chk(`c36_paths((${x},${y}),(${x + dx},${y + dy}))`) };
    }
    // from O to A(a,b), through or without B(c,d) strictly inside the rectangle
    const [a, b, c, d] = until(() => { const a = ri(2, 5), b = ri(2, 5); return [a, b, ri(1, a - 1), ri(1, b - 1)]; }, ([a, b, c, d]) => a + b <= (t === 1 ? 9 : 8) && a + b >= 5 && binom(c + d, c) * binom(a - c + b - d, a - c) >= (t === 1 ? 9 : 4));
    const x = binom(c + d, c), y = binom(a - c + b - d, a - c), T = binom(a + b, a), via = `${bin(c + d, c)}\\times ${bin(a - c + b - d, a - c)}`;
    if (t === 1) return { q: `De $O(0,0)$ à $A(${a},${b})$ en passant par $B(${c},${d})$`, a: eqs(via, `${x}\\times ${y}`, x * y), h: 'aller de $O$ à $B$, puis de $B$ à $A$ : multiplier les deux nombres de chemins', chk: chk(`c36_paths((0,0),(${a},${b}),via=(${c},${d}))`) };
    return { q: `De $O(0,0)$ à $A(${a},${b})$ sans passer par $B(${c},${d})$`, a: eqs(`${bin(a + b, a)}-${via}`, `${T}-${x * y}`, T - x * y), h: 'tous les chemins de $O$ à $A$, moins ceux qui passent par $B$', chk: chk(`c36_paths((0,0),(${a},${b}),avoid=(${c},${d}))`) };
  } },

  { id: '36.G10', c: 36, l: 2, t: 'Rangements en ligne ou en cercle sous contrainte', make() {
    const t = ri(0, 9), [X, Y] = pick(NAMES), n = ri(4, 7), n5 = ri(5, 7);
    const row = (m, pred) => chk(`c36_rows(${m},lambda s: ${pred})`);
    const photo = (m, who, wish) => `$${m}$ amis, dont ${who}, s’alignent pour une photo ; ${wish}. Nombre d’alignements ?`;
    if (t === 0) return { q: photo(n, `${X} et ${Y}`, `${X} et ${Y} veulent être côte à côte`), a: eqs(`2\\times ${n - 1}!`, 2 * fact(n - 1)),
      h: 'les « coller » : un bloc à ranger avec les autres, puis deux ordres possibles à l’intérieur du bloc', chk: row(n, 'abs(s.index(0)-s.index(1))==1') };
    if (t === 1) return { q: photo(n, `${X} et ${Y}`, `${X} et ${Y} refusent d’être côte à côte`), a: eqs(`${n}!-2\\times ${n - 1}!`, `${fact(n)}-${2 * fact(n - 1)}`, fact(n) - 2 * fact(n - 1)),
      h: 'passer au complémentaire : tous les alignements, moins ceux où ils sont côte à côte (les « coller »)', chk: row(n, 'abs(s.index(0)-s.index(1))!=1') };
    if (t === 2) return { q: photo(n, X, `${X} veut être à l’une des deux extrémités`), a: eqs(`2\\times ${n - 1}!`, 2 * fact(n - 1)), h: 'choisir l’extrémité, puis ranger librement les autres', chk: row(n, `s.index(0) in (0,${n - 1})`) };
    if (t === 3) return { q: photo(n5, `${X} et ${Y}`, `${X} et ${Y} veulent occuper les deux extrémités`), a: eqs(`2\\times ${n5 - 2}!`, 2 * fact(n5 - 2)), h: 'les placer aux deux extrémités (deux façons), puis ranger librement les autres', chk: row(n5, '{s[0],s[-1]}=={0,1}') };
    if (t === 4) return { q: photo(n, `${X} et ${Y}`, `${X} doit être à gauche de ${Y} (pas forcément à côté)`), a: eqs(`\\frac{${n}!}{2}`, fact(n) / 2),
      h: 'échanger leurs deux places : les alignements se groupent deux par deux, un seul de chaque groupe convient', chk: row(n, 's.index(0)<s.index(1)') };
    if (t === 5) {
      const m = ri(4, 8);
      return { q: `Nombre de façons d’asseoir $${m}$ convives autour d’une table ronde (deux dispositions qui se déduisent par rotation sont identiques)`, a: facAns(m - 1),
        h: 'fixer la place d’un convive pour neutraliser les rotations, puis ranger les autres', chk: chk(`c36_round(${m},lambda s: True)`) };
    }
    if (t === 6) return { q: `$${n5}$ convives, dont ${X} et ${Y}, s’assoient autour d’une table ronde, ${X} à côté de ${Y}. Nombre de dispositions, à une rotation près ?`, a: eqs(`2\\times ${n5 - 2}!`, 2 * fact(n5 - 2)),
      h: 'fixer la place de l’un pour neutraliser les rotations ; l’autre s’assoit à sa gauche ou à sa droite, puis on range les autres', chk: chk(`c36_round(${n5},lambda s: (s.index(0)-s.index(1))%${n5} in (1,${n5 - 1}))`) };
    if (t === 7) {
      const k = ri(2, 4), alt = m => `all((s[i]<${k})!=(s[i+1]<${k}) for i in range(${m - 1}))`;
      if (k === 4 || ri(0, 1)) return { q: `$${k}$ filles et $${k}$ garçons s’alignent en alternant filles et garçons. Nombre d’alignements possibles ?`, a: eqs(`2\\times ${k}!\\times ${k}!`, 2 * fact(k) ** 2),
        h: 'choisir qui commence, puis ordonner les filles entre elles et les garçons entre eux', chk: row(2 * k, alt(2 * k)) };
      return { q: `$${k}$ filles et $${k + 1}$ garçons s’alignent en alternant filles et garçons. Nombre d’alignements possibles ?`, a: eqs(`${k + 1}!\\times ${k}!`, fact(k + 1) * fact(k)),
        h: 'les plus nombreux occupent forcément les deux extrémités : ordonner les uns, puis les autres', chk: row(2 * k + 1, alt(2 * k + 1)) };
    }
    // books of two subjects on a shelf: a of mathematics, b of physics
    const [a, b] = until(() => [ri(2, 4), ri(2, 4)], ([a, b]) => a + b <= 7);
    const shelf = how => `Sur une étagère, on range $${a}$ livres de maths et $${b}$ de physique, tous différents, ${how}. Nombre de rangements ?`;
    if (t === 8) return { q: shelf('groupés par matière'), a: eqs(`2\\times ${a}!\\times ${b}!`, 2 * fact(a) * fact(b)),
      h: 'choisir la matière placée à gauche, puis ordonner les livres à l’intérieur de chaque bloc', chk: row(a + b, `c36_block(s,0,${a}) and c36_block(s,${a},${a + b})`) };
    return { q: shelf('ceux de maths restant côte à côte'), a: eqs(`${a}!\\times ${b + 1}!`, fact(a) * fact(b + 1)),
      h: 'les livres de maths forment un bloc, à ranger avec les autres livres ; puis ordonner l’intérieur du bloc', chk: row(a + b, `c36_block(s,0,${a})`) };
  } },
];
sized(FAMILIES);   // brackets as tall as the fractions they hold
