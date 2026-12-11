# Deux polyominos de cardinal premier ont le même covariogramme

**Réfutation de la condition nécessaire de [A402915](https://oeis.org/A402915).** La question est de savoir pour quelles aires on peut retrouver deux formes différentes à partir des mêmes nombres de recouvrements.

**Prolongement.** La [construction générale](famille.md) fournit une paire à 22 cases et pour toute aire à partir de 32, avec exclusion des huit symétries. La paire de 41 cases décrite ici est celle de la [première version publiée](https://doi.org/10.5281/zenodo.25106912).

## Ce qui était conjecturé

Un polyomino est un ensemble fini de cases du quadrillage, connexe par les côtés. Pour un déplacement entier $u$, on compte les cases communes à la forme et à sa copie décalée de $u$.

$$
c_P(u) = |P\cap(P+u)| = \#\{(p,q)\in P^2 : p-q=u\}.
$$

Une translation ou un demi-tour suivi d'une translation laisse tous ces nombres inchangés. Notons $a(n)$ le nombre de polyominos libres de $n$ cases pour lesquels une autre forme donne les mêmes nombres, en excluant ces deux transformations.

[Pietro Tiaraju Giavarina dos Santos](https://github.com/oeis/oeisdata/blob/4b879c092d1032513473cedff0fd13570e1b8241/seq/A402/A402915.seq) observe jusqu'à $n=18$ que $a(n)>0$ si et seulement si $n=rs$ avec $r,s\ge 3$, et conjecture cette équivalence pour tout $n$.

## Un contre-exemple à 41 cases

![Les deux formes P et Q, avec le nombre de cases par ligne](41.svg)

Les colonnes sont numérotées de 0 à 20, les lignes de 0 à 2 en descendant. Chaque intervalle du tableau inclut ses deux extrémités.

| Ligne | Colonnes de $P$ | Colonnes de $Q$ |
|---|---|---|
| 0 | 3–5, 7–9, 13–20 | 3–10, 14–16, 18–20 |
| 1 | 1–3, 5–7, 11–18 | 1–8, 12–14, 16–18 |
| 2 | 0–2, 7–12, 16–19 | 0–3, 7–12, 17–19 |

Chaque ligne contient respectivement 14, 14 et 13 cases. Pour vérifier la connexité, on peut réduire chaque intervalle horizontal à un sommet et relier deux intervalles de lignes voisines qui ont une colonne en commun. Dans $P$, les trois intervalles du milieu sont reliés entre eux par le premier intervalle du haut et le deuxième du bas. Dans $Q$, ils le sont par le deuxième intervalle du bas et le deuxième du haut. Tous les autres intervalles touchent la ligne du milieu.

Les rectangles englobants coïncident. Une translation devrait donc être nulle, ce qui est impossible puisque la case $(6,0)$ appartient seulement à $Q$. Un demi-tour échangerait les lignes extrêmes, de tailles 14 et 13.

## Pourquoi tous les recouvrements coïncident

Codons chaque case $(i,j)$ par $x^iy^j$ et une forme par la somme de ses monômes. Posons $S_m=1+x+\cdots+x^{m-1}$ et

$$
F=(x^3+xy)(S_{11}+x^4 S_3)+y^2S_{13},\qquad h=1-x^3+x^7.
$$

En développant ligne par ligne, on obtient exactement les deux tableaux ci-dessus.

$$
P=Fh,\qquad Q=F(1-x^4+x^7)=F x^7 h(x^{-1}).
$$

Le point utile est le signe moins. Le facteur $h$ vaut **1** en $x=1$ et les deux produits ont uniquement des coefficients 0 ou 1. Cette factorisation permet donc de garder une aire première.

Pour tout polynôme de Laurent $G$, écrivons $G^*(x,y)=G(x^{-1},y^{-1})$. Le coefficient de $x^u y^v$ dans $PP^*$ compte exactement les paires de cases de différence $(u,v)$. Or

$$
QQ^*=(Fx^7h^*)(F^*x^{-7}h)=FF^*hh^*=PP^*.
$$

Ainsi $a(41)>0$ alors que 41 est premier. Cela réfute l'équivalence. Le contre-exemple ne donne ni la valeur exacte de $a(41)$ ni la plus petite aire possible d'un contre-exemple.

## Vérification indépendante

Le [théorème Lean](../Conjectures/Polyomino.lean) vérifie la croissance par voisinage, l'absence de doublons et l'exclusion des deux transformations. Pour chaque forme, il énumère les $41^2$ différences ordonnées et les réarrange par une suite de partitions stables. Il démontre que chaque partition préserve les multiplicités puis vérifie l'égalité des deux listes finales. La preuve vaut pour tout déplacement de $\mathbb Z^2$.

Le [contrôle Python](../verify.py) part du dessin, relit les coordonnées Lean, compare les intersections pour les 205 décalages du rectangle des différences et vérifie aussi la factorisation. Il exclut les huit symétries du carré suivies d'une translation.

Le procédé de retournement d'un facteur est classique. Voir [Rosenblatt et Seymour, *The Structure of Homometric Sets*](https://doi.org/10.1137/0603035) et [Benassi, Bianchi et D'Ercole, *Covariogram of non-convex sets*](https://arxiv.org/abs/1003.4122). Le certificat proposé ici est la paire explicite de 41 cases.
