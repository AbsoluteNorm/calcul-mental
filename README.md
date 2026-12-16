# Calcul mental — Entraînement intensif (PWA)

Application web pour s'entraîner sur les 557 calculs du PDF *Calcul mental — Entraînement intensif*, complétés par :
- **318 calculs bonus** écrits dans le style du livre (dérivées, limites, équivalents, développements limités, intégrales) ;
- **340 familles de calculs générés** : l'app tire des nombres au hasard et calcule la réponse, donc l'énoncé change à chaque tirage (mode « Infini ») ;
- **14 chapitres supplémentaires** (17 à 30), faits uniquement de familles générées, sur les thèmes d'un cahier de calcul de première année : fractions et puissances, calcul littéral, racines carrées, second degré, exponentielle et logarithme, trigonométrie, fonctions usuelles, nombres complexes, sommes et produits, arithmétique, séries numériques, permutations, produit scalaire, fonctions de deux variables ;
- **16 chapitres d'algèbre linéaire, de dénombrement et de probabilités** (31 à 46, 160 familles générées), alignés sur les programmes de MPSI/MP et d'ECG mathématiques approfondies : espaces vectoriels, applications linéaires, valeurs propres, diagonalisation, espaces euclidiens, dénombrement, coefficients binomiaux, événements, probabilités conditionnelles, espérance et variance, lois discrètes usuelles, couples de variables, variables à densité, lois normales et gamma, inégalités et théorèmes limites, estimation.

Elle propose :
- révisions espacées, avec auto-évaluation après chaque réponse (raté / hésitant / réussi) ;
- temps mesuré pour chaque calcul ;
- statistiques de progression ;
- un **calcul du jour** à faire directement sur l'accueil (le même sur tous les appareils), la semaine en cours jour par jour et une phrase d'accueil qui dépend de tes résultats ;
- **271 conseils** : une méthode générale, puis les réflexes de chaque chapitre avec un exemple (onglet *Conseils*, et un conseil du jour sur l'accueil) ;
- **quelques sons discrets**, fabriqués par l'app (aucun fichier audio) : dernières secondes et fin d'un sprint, fin d'une session, objectif du jour atteint, record battu. *Réglages → Sons* les coupe ou ajoute un clic à chaque réponse affichée ;
- un réglage **Filière et notations** (*Réglages*) : MPSI/MP, ECG ou les deux. Une famille ou un chapitre réservé à une filière le dit à la fin de son titre — « (MP) », « (MPSI/MP) », « (ECG) » — et n'est plus proposé si tu as choisi l'autre ; le réglage fixe aussi l'écriture d'une loi (X ∼ B(n, p) ou X ↪ B(n, p)) et d'une transposée ;
- synchronisation entre appareils.

**Adresse de l'app** (une fois GitHub Pages activé) : https://absolutenorm.github.io/calcul-mental/

## Deux façons de l'utiliser

### 1. Directement sur Claude (rien à installer)
La version publiée comme artifact Claude fonctionne telle quelle.
- **Synchro** : automatique via ton compte Claude. Ouvre le lien sur l'iPad, l'iPhone ou l'ordinateur en étant connecté.
- **Icône** : dans Safari, *Partager → Sur l'écran d'accueil*.
- **Limites** : il faut une connexion, et la page s'ouvre dans claude.ai.

### 2. En vraie PWA (hors ligne, plein écran)
Ce dépôt est prêt à être servi par GitHub Pages :

1. *Settings → General → Danger Zone → Change visibility → Public* (GitHub Pages n'est gratuit que pour un dépôt public).
2. *Settings → Pages* : Source *Deploy from a branch*, branche `main`, dossier `/ (root)`, puis *Save*.
3. Au bout d'une minute environ, l'app est sur https://absolutenorm.github.io/calcul-mental/.
4. Sur l'iPad, ouvre cette adresse dans **Safari**, puis *Partager → Sur l'écran d'accueil*. Pareil sur l'iPhone.

**Synchro de la PWA** : *Réglages → Synchronisation* utilise un gist privé de ton compte GitHub. Il faut un jeton *classic* qui n'a que le droit **gist** ; l'app explique comment le créer. Colle le même jeton sur chaque appareil.

**Mises à jour** : il suffit de modifier les fichiers du dépôt. L'app récupère la nouvelle version au lancement suivant avec une connexion.

## Fichiers

| Chemin | Contenu |
|---|---|
| `index.html`, `style.css`, `js/` | l'app (aucune compilation nécessaire) |
| `data.json` | les énoncés et réponses du livre et des bonus, en LaTeX |
| `js/gen.js`, `js/gen-bases.js` | les familles de calculs générés (une fonction de tirage par famille) : chapitres 1 à 16, puis 17 à 30 |
| `js/parts/` | les familles des chapitres 31 à 46 : un module par chapitre (`ch31.js` … `ch46.js`), réunis par `index.js` ; `lib-lin.js` et `lib-proba.js` sont leurs outils communs |
| `js/tips.js` | les conseils, chapitre par chapitre (la clé `0` est la méthode générale) |
| `js/sound.js` | les sons, synthétisés avec Web Audio (quelques notes par son) |
| `vendor/katex/` | KaTeX, le moteur d'affichage des formules, inclus pour marcher hors ligne |
| `sw.js`, `manifest.webmanifest`, `icons/` | ce qui rend l'app installable et utilisable hors ligne |
| `src/chNN.txt` | source lisible des énoncés du livre, un fichier par chapitre ; `src/ch17-30.txt` et `src/ch31-46.txt` déclarent les chapitres sans énoncé du livre |
| `src/bonusNN.txt` | source des calculs bonus, même format, identifiants `6.B12` |
| `tools/` | `build.mjs` reconstruit `data.json` depuis `src/` ; `check.mjs` produit une planche à relire contre le PDF ; les outils de vérification sont décrits ci-dessous |

**Corriger ou ajouter un calcul** :
1. Modifie `src/chNN.txt` ou `src/bonusNN.txt` (le format est décrit en tête de `tools/lib.mjs`).
2. Lance `cd tools && npm install && npm install playwright && cd .. && node tools/build.mjs`.

**Vérifier les réponses** (Python avec `pip install sympy mpmath antlr4-python3-runtime==4.11.1`) :
- **Bonus** : `python3 tools/verify_bonus.py` relit l'énoncé et la réponse affichés, puis recalcule la réponse (dérivation formelle, limites, développements limités, intégration numérique).
- **Familles générées** : `node tools/gen_samples.mjs 300 > samples.json && python3 tools/verify_gen.py samples.json` tire 300 énoncés par famille et recalcule chaque réponse. Les recalculs propres aux chapitres 31 à 46 sont dans `tools/chk/chNN.py`.
- **Un seul chapitre de `js/parts/`** : `node tools/part_check.mjs 35` tire, affiche et recalcule 300 énoncés par famille du chapitre 35 ; `node tools/hang_check.mjs 35` vérifie qu'aucun tirage ne peut tourner sans fin.

**Vérifier les conseils** : `node tools/check_tips.mjs` affiche chaque formule de `js/tips.js` avec KaTeX et signale celles qui ne passent pas, ainsi qu'un chapitre sans conseil.

**Ajouter une famille générée** : ajoute une entrée à `GENERATORS` dans `js/gen.js` (chapitres 1 à 16), à `BASES` dans `js/gen-bases.js` (chapitres 17 à 30) ou à `FAMILIES` dans `js/parts/chNN.js` (chapitres 31 à 46). Une famille réservée à une filière termine son titre par « (MP) », « (MPSI/MP) » ou « (ECG) ». Son identifiant (`6.G6`) ne doit plus changer ensuite, car les statistiques y sont rattachées.

## Données
- **Stockage** : tout est gardé sur l'appareil (localStorage) et copié dans le cloud (compte Claude ou gist GitHub).
- **Fusion** : les appareils fusionnent leurs sessions sans s'écraser.
- **Sauvegarde** : *Réglages → Sauvegarde* exporte ou importe un fichier JSON.
