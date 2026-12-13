# Deux conjectures de l'OEIS vérifiées en Lean 4

[English](README.md) · Français

Emile BUNEL HORRIERE · [Lire l’article (PDF, 10 pages)](article/oeis-2.0.0.pdf) · [Zenodo · DOI 10.5281/zenodo.25107722](https://doi.org/10.5281/zenodo.25107722)

**Version 2.0.0** · Combinatoire · Lean 4.24.0 et Mathlib 4.24.0

| Question | Résultat | Démonstration | Théorème Lean |
|---|---|---|---|
| [A402915](https://oeis.org/A402915) · Polyominos | Contre-exemple à 22 cases et paires non congruentes pour toute aire $n\ge32$ | [Construction et dénombrement](notes/famille.md) | [Existence](Conjectures/Family.lean) · [Borne exponentielle](Conjectures/FreeBound.lean) |
| [A403328](https://oeis.org/A403328) · Permanent maximal | Maximum démontré dès 7, unique dès 3 | [Comparaison des matrices](notes/permanent.md) | [Unicité](Conjectures/Unique.lean) · [Écart optimal](Conjectures/Margin.lean) |

**Combien de polyominos ont un partenaire ?** Pour tout $n\ge41$, il y en a au moins $2\cdot5^{\lfloor(n-41)/7\rfloor}$ à translation, rotation et réflexion près. Par exemple, à 62 cases la construction en donne 250. Le [premier exemple](notes/polyominos.md), illustré ci-dessous, garde son propre certificat de 41 cases. La nouvelle construction exclut les huit symétries en Lean et fournit des contre-exemples d’aire première arbitrairement grande.

![Polyominos P et Q de même covariogramme, 41 cases chacun](notes/41.svg)

**Quelle matrice gagne ?** Parmi les matrices de Hessenberg–Toeplitz supérieures admissibles, la gagnante porte $n+1$ sous la diagonale et $n,n-1,\ldots,1$ en première ligne pour $n\ge7$. Elle change entre les tailles 6 et 7. Pour $n\ge8$, placer une valeur plus petite sous la diagonale coûte au moins $59\,547\,135\,n^n/16\,777\,216$ sur le permanent. Seule la matrice de taille 8 avec $b=8$ et la première ligne $(9,7,6,5,4,3,2,1)$ atteint cette borne. Cette borne ne compare pas les dispositions qui gardent $n+1$ sous la diagonale.

**Deuxième permanent sans contrainte.** Le [complément du 13 décembre 2026](article/second.pdf), distinct de la V2 sur Zenodo, classe toutes les matrices au deuxième rang. Pour $n\ge8$, on garde $b=n+1$ et on échange uniquement le 1 et le 2 de la première ligne. Cette matrice est seule au deuxième rang. Son permanent vaut

$$
\mathrm{A403328}(n)-(n-1)(n+1)^{n-2}.
$$

Pour $n\ge8$, le deuxième permanent dépasse le troisième d’au moins $(n+1)^{n-3}$. À la taille 8, cette borne garantit 59 049 et l’énumération donne 6 554 439. Le théorème `HT.sharpSecond` dans [Second.lean](Conjectures/Second.lean) réunit les deux matrices, leur écart exact et la borne pour les suivantes. Il porte sur les permutations de $1,\ldots,n+1$.

À la taille 7, on échange plutôt la diagonale principale et la sous-diagonale. À la taille 2, quatre matrices partagent la deuxième valeur. Pour les tailles 3 à 6, la [preuve des petits cas](Conjectures/SecondSmall.lean) utilise au total 32 lignes de comparaison en plus des gagnantes.

[La première version sur Zenodo](https://doi.org/10.5281/zenodo.25106912) contient le cas de 41 cases et la preuve du maximum. [Malcolm McBratney](https://doi.org/10.5281/zenodo.25092096) avait déjà déposé une démonstration du maximum. Les prolongements sont décrits ici sans revendication de priorité.

### Abstract

For every area $n\ge32$, we construct two edge-connected polyominoes with identical discrete covariograms that are inequivalent under all lattice isometries. A pair of area 22 already refutes the proposed factorization criterion. For $n\ge41$, at least $2\cdot5^{\lfloor(n-41)/7\rfloor}$ free polyominoes admit a partner. We also prove that the maximizing upper Hessenberg–Toeplitz matrix in A403328 is unique for each $n\ge3$, and give a sharp uniform lower bound on the loss from choosing a smaller subdiagonal for $n\ge8$. The proofs use Lean 4 and Mathlib’s permutation-sum definition of the permanent.

### Reproduire les preuves

Avec [Elan](https://lean-lang.org/install/) et Python 3.10 ou plus récent, lancer depuis la racine du dépôt les commandes suivantes. Le premier lancement nécessite le téléchargement des dépendances de Mathlib.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Permanent Mathlib.GroupTheory.Perm.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.NatAntidiagonal Mathlib.Algebra.BigOperators.Intervals Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum Mathlib.Tactic.IntervalCases Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Prime.Infinite Mathlib.Data.List.FinRange
./verify.sh
```

Le script exécute `lake build`, puis [Audit.lean](Audit.lean) contrôle les dépendances axiomatiques des théorèmes et certificats principaux. Seuls les axiomes usuels `propext`, `Quot.sound` et `Classical.choice` sont autorisés. Les calculs finis des preuves utilisent `decide +kernel`. Les fichiers `lean-toolchain` et `lake-manifest.json` fixent les versions utilisées.

Les contrôles indépendants de [verify.py](verify.py) nécessitent uniquement la bibliothèque standard de Python. Ils comparent le dessin aux listes Lean, calculent les recouvrements par intersections et testent les huit symétries du carré. Ils énumèrent toutes les affectations par calcul direct pour les tailles 2 à 7, puis par récurrence à la taille 8. Ils vérifient aussi les 32 lignes de comparaison, la borne sous le deuxième rang à la taille 8 et la formule de l’écart entre les deux premiers jusqu’à 19. [verify_extensions.py](verify_extensions.py) contrôle les 18 petites paires, 2 184 formes libres, les identités polynomiales et les certificats numériques de l’écart. Le premier passage de Lean peut prendre plusieurs minutes à cause des calculs de différences vérifiés par le noyau.

### Recompiler l’article

Dans le répertoire [article](article), exécuter `tectonic -X compile article.tex` avec Tectonic et `tectonic -X compile second.tex` pour le complément. Les figures vectorielles sont fournies. On peut les régénérer depuis les coordonnées des certificats Lean en exécutant `python3 draw.py` dans ce même répertoire avec ReportLab installé.

### Sources et portée

Les deux questions sont celles de l'[export OEIS du 11 décembre 2026](https://github.com/oeis/oeisdata/commit/4b879c092d1032513473cedff0fd13570e1b8241). Les notes créditent les auteurs des énoncés et des calculs préalables. Le [dépôt de Cinna Davis](https://github.com/1337isnot1337/solved-conjectures) a inspiré la présentation.

La recherche des exemples, la construction des arguments, les textes et la formalisation ont été réalisés avec OpenAI Codex. Plusieurs agents ont participé aux recherches et aux vérifications. La vérification formelle porte sur les énoncés précisés dans les fichiers Lean. Aucune évaluation par des pairs humains ni aucune priorité scientifique ne sont revendiquées.

Cette archive est diffusée sous licence [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Les dépendances externes conservent leurs licences respectives.
