# Deux conjectures de l'OEIS vérifiées en Lean 4

[English](README.md) · Français

**[V4 sur Zenodo](https://doi.org/10.5281/zenodo.25155059)** · [Article en anglais, 8 pages](article/stabilization.pdf) · [Données exactes (CSV)](data/A403328-ranked-suffixes.csv)

Pour chaque nombre fixé de rangs, une même liste ordonnée de fins de ligne donne les meilleures matrices à partir d'une taille explicite. Les seuils minimaux sont 9, 90 et 611 pour les 10, 100 et 1 000 premiers rangs. Le corollaire 4 déduit sur papier le comportement asymptotique de la longueur minimale et une borne sous-polynomiale sur le seuil. La formalisation Lean couvre les bornes finies, les trois seuils et les deux exemples sous contrainte.

Emile BUNEL HORRIERE · [Lire l’article (PDF, 10 pages)](article/oeis-2.0.0.pdf) · [Supplément en anglais, 5 pages](article/second.pdf) · [Zenodo v3.0.0](https://doi.org/10.5281/zenodo.25151150)

**V3 archivée et [complément sur les rangs (PDF)](article/stability.pdf)** · [Seuils exacts et application (PDF)](article/thresholds.pdf) · Combinatoire · Lean 4.24.0 et Mathlib 4.24.0

| Question | Résultat | Démonstration | Théorème Lean |
|---|---|---|---|
| [A402915](https://oeis.org/A402915) · Polyominos | Contre-exemple à 22 cases et paires non congruentes pour toute aire $n\ge32$ | [Construction et dénombrement](notes/famille.md) | [Existence](Conjectures/Family.lean) · [Borne exponentielle](Conjectures/FreeBound.lean) |
| [A403328](https://oeis.org/A403328) · Permanent maximal | Maximum démontré dès 7, unique dès 3 | [Comparaison des matrices](notes/permanent.md) | [Unicité](Conjectures/Unique.lean) · [Écart optimal](Conjectures/Margin.lean) |
| [A403328](https://oeis.org/A403328) · Classement sans contrainte | Deuxième rang dès 2, trois premiers rangs et écarts exacts dès 8 | [Supplément](article/second.pdf) | [Deuxième rang](Conjectures/SecondSmall.lean) · [Trois premiers rangs](Conjectures/Third.lean) |
| [A403328](https://oeis.org/A403328) · Stabilisation | Dix premiers dès 8, classement stable dès 9 et théorème général à rang fixé | [Complément](article/stability.pdf) | [Dix rangs](Conjectures/Ten.lean) · [Rang fixé](Conjectures/Stability.lean) |

**Combien de polyominos ont un partenaire ?** Pour tout $n\ge41$, il y en a au moins $2\cdot5^{\lfloor(n-41)/7\rfloor}$ à translation, rotation et réflexion près. Par exemple, à 62 cases la construction en donne 250. Le [premier exemple](notes/polyominos.md), illustré ci-dessous, garde son propre certificat de 41 cases. La nouvelle construction exclut les huit symétries en Lean et fournit des contre-exemples d’aire première arbitrairement grande.

![Polyominos P et Q de même covariogramme, 41 cases chacun](notes/41.svg)

**Quelle matrice gagne ?** Parmi les matrices de Hessenberg–Toeplitz supérieures admissibles, la gagnante porte $n+1$ sous la diagonale et $n,n-1,\ldots,1$ en première ligne pour $n\ge7$. Elle change entre les tailles 6 et 7. Pour $n\ge8$, placer une valeur plus petite sous la diagonale coûte au moins $59\,547\,135\,n^n/16\,777\,216$ sur le permanent. Seule la matrice de taille 8 avec $b=8$ et la première ligne $(9,7,6,5,4,3,2,1)$ atteint cette borne. Cette borne ne compare pas les dispositions qui gardent $n+1$ sous la diagonale.

**Quelles matrices donnent les trois plus grands permanents ?** Le [supplément du 13 décembre 2026](article/second.pdf) traite toutes les permutations. Pour $n\ge8$, les trois premières matrices ont $b=n+1$ et leur première ligne commence par $n,n-1,\ldots,4$. Seules les trois dernières entrées changent.

| Rang | Fin de la première ligne | Écart avec le rang précédent | Permanent à $n=8$ |
|---|---|---|---:|
| Premier | $3,2,1$ | — | 1 911 086 344 |
| Deuxième | $3,1,2$ | $(n-1)(n+1)^{n-2}$ | 1 907 366 257 |
| Troisième | $2,3,1$ | $(2n^2-2n-1)(n+1)^{n-3}$ | 1 900 811 818 |

Le théorème [HT.threeHighest](Conjectures/Third.lean) établit l’unicité à chacun des trois rangs et les deux écarts exacts. Le [lemme 4 de McBratney](https://doi.org/10.5281/zenodo.25110793) contrôle la croissance des permanents des blocs principaux même lorsque la première ligne n’est pas triée. On en déduit l’écart exact entre les deuxième et troisième rangs, qui renforce la borne de [HT.sharpSecond](Conjectures/Second.lean). Le troisième rang en dessous de 8 reste hors du champ de ce théorème.

À la taille 7, on obtient le deuxième rang en échangeant la diagonale principale et la sous-diagonale du maximum. À la taille 2, quatre matrices partagent la deuxième valeur. Pour les tailles 3 à 6, la [preuve des petits cas](Conjectures/SecondSmall.lean) utilise au total 32 lignes de comparaison en plus des gagnantes.

[La première version sur Zenodo](https://doi.org/10.5281/zenodo.25106912) contient le cas de 41 cases et la preuve du maximum. [Malcolm McBratney](https://doi.org/10.5281/zenodo.25092096) avait déjà déposé une démonstration du maximum. La [V2](https://doi.org/10.5281/zenodo.25107722) traite les cas d’égalité et l’écart sous contrainte. Voir le [périmètre des recherches bibliographiques](notes/en/second-sources.md).

## Les dix premiers rangs et le cas général

Le [complément en français, 6 pages](article/stability.pdf) prolonge la [V3 archivée sur Zenodo](https://doi.org/10.5281/zenodo.25151150). [HT.tenHighest](Conjectures/Ten.lean) donne les dix plus grands permanents distincts parmi **toutes** les matrices admissibles pour chaque $n\ge8$. Une seule matrice atteint chaque valeur. Elle porte $n+1$ sous la diagonale et commence par $n,n-1,\ldots,6$. Pour $n\ge9$, les cinq dernières entrées de la première ligne se lisent de gauche à droite dans cet ordre de classement.

| Rang | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| Fin de ligne | 54321 | 54312 | 54231 | 54213 | 53421 | 54132 | 53412 | 54123 | 53241 | 45321 |

À l'ordre 8, seules les deux dernières places s'inversent. [HT.sharpTen](Conjectures/Ten.lean) établit donc le **seuil exact de 9**. L'écart entre les rangs 9 et 10 passe de 409 698 à 25 450 000 entre ces deux ordres. Le [lemme de préfixe](Conjectures/Barrier.lean) ramène la comparaison à 24 permutations et un échange adjacent dès l'ordre 9.

Pour chaque $r$ fixé, [HT.Stable.fixedRanks](Conjectures/Stability.lean) donne une liste ordonnée de $r$ fins de longueur $L$ qui reste valable pour **tout** $n+1\ge D(L)$. Les [polynômes de perte](Conjectures/RankPoly.lean) permettent de trier ces fins une seule fois par clés entières.

Deux améliorations réduisent la borne. En [soustrayant les pertes avant de les majorer](Conjectures/Cutoff.lean), on divise par deux la borne sur $n$ à longueur fixée, avec arrondi inférieur. Puis [HT.Stable.capacity_eq](Conjectures/Capacity.lean) compte les fins pour lesquelles le terme constant de la perte est inférieur d'au moins deux unités à celui du meilleur échange extérieur. On peut raccourcir les fins dès que ce nombre atteint $r$. [HT.Stable.halves](Conjectures/Stability.lean) garantit pour tout $r$ que la nouvelle borne sur $n$ est au plus la moitié de la [précédente](https://github.com/isaack31/oeis-lean-proofs/blob/0f7ef2f8f98317ab5e91f9f65a95ff647ac75048/article/stability.pdf).

| Rangs $r$ | Longueur avant → après | Fins avec la marge requise | Ancienne borne sur $n$ | Nouvelle borne sur $n$ |
|---:|---:|---:|---:|---:|
| 10 | 6 → 5 | 30 | 16 320 | 1 632 |
| 100 | 8 → 6 | 104 | 344 344 | 8 160 |
| 1 000 | 10 → 8 | 1 870 | 6 329 952 | 172 172 |

Ces bornes sont suffisantes. Pour dix rangs, la comparaison directe donne déjà le seuil optimal de 9. [HT.Stable.fixedRanksTen](Conjectures/StableTen.lean) identifie les dix premières fins du théorème général pour chaque $r\ge10$. Par exemple, pour les cent premiers rangs, six entrées suffisent. Les dix premières fins commencent par 6 et se terminent par les cinq chiffres du tableau.

La commande `python3 ranks.py 100 --limit 10` affiche les dix premières fins du calcul pour cent rangs. Omettre `--limit 10` pour les obtenir toutes. Le [programme Python](ranks.py) parcourt les permutations par échanges adjacents avec une file de priorité. Lean certifie le critère de tri et le classement des dix premières matrices. Le code Python est testé séparément.

### Seuils optimaux et optimisation sous contrainte

Le [complément de trois pages](article/thresholds.pdf) établit deux seuils pour **l'ordre complet** des premiers rangs. Les paramètres sont la sous-diagonale $n+1$, le début de ligne décroissant $n,\ldots,L+1$ et une fin de longueur $L$. Chaque rang a un unique témoin parmi toutes les matrices admissibles.

| Rangs | $L$ | Borne générale sur $n$ | Seuil minimal | Inversion à l'ordre précédent |
|---:|---:|---:|---:|---|
| [100](Conjectures/Threshold100.lean) | 6 | 8 160 | **90** | rangs 31 et 32 à 89 |
| [1 000](Conjectures/Threshold1000.lean) | 8 | 172 172 | **611** | rangs 416 et 417 à 610 |

[La preuve](Conjectures/SharpMain.lean) certifie les comparaisons adjacentes et l'exhaustivité en [comptant les permutations](Conjectures/SharpCount.lean) pour chaque coefficient des polynômes translatés. Elle exclut tout seuil plus petit, même avec une autre longueur de fin. Le seuil de stabilisation de l'ensemble sans l'ordre est une question distincte.

Avec une contrainte supplémentaire, [la première matrice admissible du classement](Conjectures/SharpChoice.lean) est optimale. Pour une case supérieure droite valant au moins 7, [le rang 799](Conjectures/Sharp.lean) donne l'unique optimum dès $n\ge611$. La ligne se termine par `86543217`. Si aucune des fins testées ne convient, le programme signale que le résultat reste indéterminé.

```sh
python3 sharp_ranks.py 1000 611 --corner-min 7 --limit 1
python3 sharp_ranks.py --bench
python3 generate_sharp.py
```

Le [test de performance](sharp_ranks.py) compare la recherche par file de priorité avec la réutilisation d'une liste préparée une fois. Pour 20 requêtes simulées de tailles 611 à 630, les temps médians sur 11 essais appariés sont de 106,2 ms contre 22,5 ms, préparation incluse, avec les mêmes rangs, matrices et permanents entiers. Sur une seule requête sans liste préparée, la recherche directe est plus rapide. Ces mesures sur Mac arm64 avec CPython 3.14.5 concernent la famille A403328. [Le contrôle reproductible](generate_sharp.py) énumère les fins, recalcule les témoins par récurrence et vérifie les fichiers Lean générés. Seule l'option `--write` les remplace.

Dans le [tableau des classements](data/A403328-ranked-suffixes.csv), choisir le groupe `r` et une taille $n$ au moins égale à `min_n`. Prendre $d=n+1$ sous la diagonale et compléter le début de ligne décroissant $n,\ldots,L+1$ par la colonne `suffix`, lue de gauche à droite. Les colonnes `c0` à `c7` donnent l'écart exact au maximum par la formule $d^{n-L}\sum_{j=0}^7 c_jd^j$. Le fichier contient trois listes emboîtées de 10, 100 et 1 000 lignes. La commande `python3 export_ranks.py` contrôle ce CSV et `--write` le régénère.

### Abstract

For every area $n\ge32$, we construct two edge-connected polyominoes with identical discrete covariograms that are inequivalent under all lattice isometries. A pair of area 22 already refutes the proposed factorization criterion. For $n\ge41$, at least $2\cdot5^{\lfloor(n-41)/7\rfloor}$ free polyominoes admit a partner. We also prove that the maximizing upper Hessenberg–Toeplitz matrix in A403328 is unique for each $n\ge3$, and give a sharp uniform lower bound on the loss from choosing a smaller subdiagonal for $n\ge8$. The supplement determines the second rank for all $n\ge2$ and the three highest distinct permanents, their unique witnesses and both exact gaps for $n\ge8$. A subsequent note proves stabilization at every fixed rank with an explicit sufficient bound and determines the ten largest permanents from order 8 onward, with exact stabilization at order 9. The exact stabilization thresholds are 90 for 100 ranks and 611 for 1,000 ranks. The proofs use Lean 4 and Mathlib’s permutation-sum definition of the permanent.

### Reproduire les preuves

Avec [Elan](https://lean-lang.org/install/) et Python 3.10 ou plus récent, lancer depuis la racine du dépôt les commandes suivantes. Le premier lancement nécessite le téléchargement des dépendances de Mathlib.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Permanent Mathlib.GroupTheory.Perm.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.NatAntidiagonal Mathlib.Algebra.BigOperators.Intervals Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum Mathlib.Tactic.IntervalCases Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Prime.Infinite Mathlib.Data.List.FinRange Mathlib.Algebra.Polynomial.Eval.Defs Mathlib.Algebra.Polynomial.Degree.Support Mathlib.Algebra.Polynomial.Degree.Lemmas Mathlib.Data.Fintype.Perm Mathlib.Data.Finset.Sort
./verify.sh
```

Le script exécute `lake build`, puis [Audit.lean](Audit.lean) contrôle les dépendances axiomatiques de 91 théorèmes et certificats. Seuls les axiomes usuels `propext`, `Quot.sound` et `Classical.choice` sont autorisés. Les calculs finis des preuves utilisent `decide +kernel`. Les fichiers `lean-toolchain` et `lake-manifest.json` fixent les versions utilisées.

Les contrôles indépendants de [verify.py](verify.py) nécessitent uniquement la bibliothèque standard de Python. Ils comparent le dessin aux listes Lean, calculent les recouvrements par intersections et testent les huit symétries du carré. Ils énumèrent toutes les affectations par calcul direct pour les tailles 2 à 7, puis par récurrence à la taille 8. Ils vérifient aussi les 32 lignes de comparaison, les dix premières valeurs par somme directe aux tailles 8 et 9, et les écarts entre les rangs 3 et 4 puis 9 et 10 jusqu’à la taille 80. À la taille 9, l’énumération porte sur les lignes de sous-diagonale 10, les autres sous-diagonales étant exclues par la preuve. L'énumération exhaustive contrôle les effectifs pour les longueurs 4 à 8 et vérifie aussi le tri des clés pour les longueurs 5, 6 et 8. [verify_extensions.py](verify_extensions.py) contrôle les 18 petites paires, 2 184 formes libres, les identités polynomiales et les certificats numériques de l’écart. Le premier passage de Lean peut prendre plusieurs minutes à cause des calculs de différences vérifiés par le noyau.

Après compilation, `lake env python3 benchmark_ten.py` compare les six preuves de [l'ordre 8](Conjectures/TenSmall.lean) à celles du commit `0f7ef2f`, qui doit être présent dans le dépôt local. Le [script](benchmark_ten.py) lance deux processus Lean distincts avec les mêmes imports et un seul fil d'exécution. En rejetant les répétitions dès qu'elles apparaissent, le total mesuré par `#count_heartbeats` passe de 50 710 à 9 343. Cette mesure porte sur le travail de Lean pour ces six preuves. Elle ne permet pas de déduire le temps de compilation du projet entier.

### Recompiler l’article

Dans le répertoire [article](article), compiler le manuscrit de la V4 avec `tectonic -X compile stabilization.tex`. Exécuter `tectonic -X compile article.tex` avec Tectonic et `tectonic -X compile second.tex` pour le supplément de la V3. Les commandes `tectonic -X compile stability.tex` et `tectonic -X compile thresholds.tex` produisent les deux compléments sur la stabilisation. La figure du classement est fournie et se régénère avec `python3 draw_ranks.py` et ReportLab. Les figures vectorielles des polyominos sont fournies. On peut les régénérer depuis les coordonnées des certificats Lean en exécutant `python3 draw.py` dans ce même répertoire avec ReportLab installé.

### Sources et portée

Les deux questions sont celles de l'[export OEIS du 11 décembre 2026](https://github.com/oeis/oeisdata/commit/4b879c092d1032513473cedff0fd13570e1b8241). Les notes créditent les auteurs des énoncés et des calculs préalables. Le [dépôt de Cinna Davis](https://github.com/1337isnot1337/solved-conjectures) a inspiré la présentation.

La recherche des exemples, la construction des arguments, les textes et la formalisation ont été réalisés avec OpenAI Codex. Plusieurs agents ont participé aux recherches et aux vérifications. La vérification formelle porte sur les énoncés précisés dans les fichiers Lean. Aucune évaluation par des pairs humains ni aucune priorité scientifique ne sont revendiquées.

Cette archive est diffusée sous licence [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Les dépendances externes conservent leurs licences respectives.
