# Deux conjectures de l'OEIS vérifiées en Lean 4

**11 décembre 2026** · Combinatoire · Lean 4.24.0 et Mathlib 4.24.0

| Question | Résultat | Démonstration | Théorème Lean |
|---|---|---|---|
| [A402915](https://oeis.org/A402915) · Polyominos de même covariogramme | **Réfutée** à 41 cases | [Deux formes explicites](notes/polyominos.md) | [`Polyomino.refutation`](Conjectures/Polyomino.lean) |
| [A403328](https://oeis.org/A403328) · Permanent maximal | **Démontrée** pour tout $n\ge 7$ | [Réduction à deux matrices](notes/permanent.md) | [`HT.maximumPermanent`](Conjectures/Matrix.lean) |

![Polyominos P et Q de même covariogramme, 41 cases chacun](notes/41.svg)

**Pourquoi 41 suffit.** Pour chaque déplacement possible, les deux formes recouvrent exactement autant de leurs propres cases. Elles sont connexes et aucune translation ni aucun demi-tour suivi d'une translation ne les superpose. Comme 41 est premier, la condition de factorisation proposée dans A402915 échoue.

**Pourquoi 7 est le seuil.** Dans la famille de matrices de Hessenberg–Toeplitz considérée, placer $n+1$ sous la diagonale et $n,n-1,\ldots,1$ sur la première ligne maximise le permanent dès $n=7$. L'argument de [comparaison](Conjectures/Permanent.lean) réduit les $(n+1)!$ affectations à deux candidates. Leur ordre s'inverse entre 6 et 7. Le [passage à la définition de Mathlib](Conjectures/Matrix.lean) est inclus dans la preuve.

## Abstract

We disprove the proposed factorization criterion in OEIS A402915 by exhibiting two edge-connected 41-cell polyominoes with identical discrete covariograms which are distinct up to translation and central inversion. We also prove Fatih Sik's conjecture that A403328 equals A403267 for every $n\ge7$. Among the specified upper Hessenberg–Toeplitz matrices, the permanent is maximized by assigning $n+1$ to the subdiagonal and $n,n-1,\ldots,1$ to the first row. Both results are formalized in Lean, including the link to Mathlib's permutation-sum definition of the permanent.

## Reproduire les preuves

Avec [Elan](https://lean-lang.org/install/) et Python 3.10 ou plus récent, lancer depuis la racine du dépôt les commandes suivantes. Le premier lancement nécessite le téléchargement des dépendances de Mathlib.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Permanent Mathlib.GroupTheory.Perm.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.NatAntidiagonal Mathlib.Algebra.BigOperators.Intervals Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum Mathlib.Tactic.IntervalCases
./verify.sh
```

Le script exécute `lake build`, puis [Audit.lean](Audit.lean) contrôle les dépendances axiomatiques des deux énoncés. Seuls les axiomes usuels `propext`, `Quot.sound` et `Classical.choice` sont autorisés. Les calculs finis des preuves utilisent `decide +kernel`. Les fichiers `lean-toolchain` et `lake-manifest.json` fixent les versions utilisées.

Les contrôles indépendants de [verify.py](verify.py) nécessitent uniquement la bibliothèque standard de Python. Ils comparent le dessin aux listes Lean, calculent les recouvrements par intersections et testent les huit symétries du carré. Pour les matrices de taille 2 à 7, ils énumèrent les affectations et calculent directement les permanents. Ils comparent aussi les deux candidates par récurrence de 7 à 19.

## Sources et portée

Les deux questions sont celles de l'[export OEIS du 11 décembre 2026](https://github.com/oeis/oeisdata/commit/4b879c092d1032513473cedff0fd13570e1b8241). Les notes créditent les auteurs des énoncés et des calculs préalables. Le [dépôt de Cinna Davis](https://github.com/1337isnot1337/solved-conjectures) a inspiré la présentation.

La recherche des exemples, la construction des arguments, les textes et la formalisation ont été réalisés avec OpenAI Codex à la demande de l'utilisateur. Deux autres agents ont effectué des relectures et des contrôles indépendants. La vérification formelle porte sur les énoncés précisés dans les fichiers Lean. Aucune évaluation par des pairs humains ni aucune priorité scientifique ne sont revendiquées.
