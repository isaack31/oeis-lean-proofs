# Quelle disposition maximise le permanent ?

**Théorème.** Pour tout $n\ge 7$, la suite [A403328](https://oeis.org/A403328) est égale à [A403267](https://oeis.org/A403267). Le maximum est atteint en plaçant $n+1$ sous la diagonale principale puis $n,n-1,\ldots,1$ sur la première ligne.

[Stefano Spezia a défini les suites](https://github.com/oeis/oeisdata/blob/4b879c092d1032513473cedff0fd13570e1b8241/seq/A403/A403328.seq). Fatih Sik a formulé la conjecture le 10 décembre 2026 après des [calculs jusqu'à la taille 15](https://github.com/FatihSik/oeis/blob/520d9a50aa3cc1242ca787a2b99cddc9f1318094/A403325-hessenberg-toeplitz/README.md).

**Unicité.** Parmi les matrices supérieures considérées, la gagnante est unique pour toute taille $n\ge3$. La taille 2 fait exception avec deux gagnantes.

[Malcolm McBratney](https://doi.org/10.5281/zenodo.25092096) a publié une preuve du maximum avant [notre première version](https://doi.org/10.5281/zenodo.25106912). La présente démonstration précise les cas d’égalité et réduit de treize à deux les tailles à comparer directement pour $n\ge7$. Elle ne revendique aucune priorité.

## 1. Deux places convoitées

On distribue les entiers de 1 à $n+1$, chacun une fois, entre $b$ et les $n$ nombres $a_0,\dots,a_{n-1}$ d'une matrice de Hessenberg–Toeplitz supérieure.

$$
M=\begin{pmatrix}
a_0&a_1&a_2&\cdots&a_{n-1}\\
b&a_0&a_1&\cdots&a_{n-2}\\
0&b&a_0&\cdots&a_{n-3}\\
\vdots&\ddots&\ddots&\ddots&\vdots\\
0&\cdots&0&b&a_0
\end{pmatrix}.
$$

Le permanent additionne les produits obtenus en prenant une entrée par ligne et par colonne, tous avec un signe positif. Le nombre $a_0$ apparaît $n$ fois. Le nombre $b$ intervient quant à lui avec des puissances élevées. Où faut-il placer la plus grande valeur ? Nous allons réduire les $(n+1)!$ affectations aux deux suivantes.

| Matrice | Sous-diagonale $b$ | Première ligne |
|---|---|---|
| $A$ | $n+1$ | $n,n-1,n-2,\ldots,1$ |
| $B$ | $n$ | $n+1,n-1,n-2,\ldots,1$ |

## 2. Une identité de comparaison

Fixons une affectation et posons $u_i=b^ia_i$. Notons $P_m$ le permanent du bloc supérieur gauche de taille $m$, avec $P_0=1$. Si la première ligne choisit la colonne d'indice $i$ (depuis 0), les $i$ premières colonnes imposent chacune un facteur $b$. Le reste est un bloc de taille $m-i-1$. Ainsi

$$
P_{m+1}=\sum_{i=0}^m u_iP_{m-i}\qquad (0\le m<n).
$$

Pour une seconde affectation de poids $v_i$, notons $Q_m$ les permanents correspondants. Posons $H_m=\sum_{j=0}^m P_jQ_{m-j}$. En séparant le terme $P_0Q_{m+1}$, puis en procédant de même à l'autre extrémité, on obtient

$$
H_{m+1}=Q_{m+1}+\sum_{i=0}^m u_iH_{m-i}
       =P_{m+1}+\sum_{i=0}^m v_iH_{m-i}.
$$

Par conséquent,

$$
Q_n-P_n=\sum_{i=0}^{n-1}(v_i-u_i)H_{n-1-i}. \tag{1}
$$

Nous utiliserons deux faits simples.

* Si $d\le u_0+v_0$ et $Q_{k+1}\ge dQ_k$ pour $1\le k<n$, alors $H_{k+1}\ge dH_k$ dès $k=0$. En effet $H_1=u_0+v_0$ et $H_0=1$. L'induction suit de la première expression de $H_{k+1}$ en appliquant l'hypothèse à chaque terme sauf le dernier, qui est positif.
* Si les sommes initiales d'une suite $x$ sont toutes majorées par celles d'une suite $y$, alors $\sum x_iw_i\le\sum y_iw_i$ pour tous poids décroissants et positifs au sens large. On écrit $w_i=\sum_{j=i}^{n-1}(w_j-w_{j+1})$ avec $w_n=0$, puis on échange les sommes.

En particulier $w_i=d^iH_{n-1-i}$ est décroissant sous les hypothèses du premier fait.

## 3. Réduction à deux matrices

**Si $b=n+1$, comparons avec $A$.** Prenons $d=n+1$ et $v_i=(n+1)^i(n-i)$. On a $u_0+v_0\ge d$. Pour $0\le i<n-1$, $v_{i+1}\ge v_i$ car $(n+1)(n-i-1)\ge n-i$. Ainsi, pour $1\le k<n$,

$$
Q_{k+1}=nQ_k+\sum_{i=0}^{k-1}v_{i+1}Q_{k-1-i}
       \ge nQ_k+Q_k.
$$

La somme des $k$ premières valeurs de $a$ ne peut dépasser celle des $k$ plus grands entiers parmi $1,\ldots,n$. La comparaison pondérée avec $w_i=(n+1)^iH_{n-1-i}$ donne $P_n\le Q_n$ par (1).

**Si $b\le n$, comparons avec $B$.** Prenons $d=n$ et notons $c=(n+1,n-1,n-2,\ldots,1)$ la première ligne de $B$. Alors $v_i=n^ic_i$. Le seul terme $c_0Q_k$ donne déjà $Q_{k+1}\ge nQ_k$. Les poids $w_i=n^i H_{n-1-i}$ sont donc décroissants.

Pour $i\ge 1$, $n b^i\le b n^i$. Il suffit de comparer les sommes initiales de $x=(na_0,ba_1,\ldots,ba_{n-1})$ et $y=(nc_0,\ldots,nc_{n-1})$. En effet $\sum n u_i H_{n-1-i}\le\sum x_i w_i$ et $\sum y_i w_i=\sum n v_i H_{n-1-i}$.

Le premier terme vérifie $x_0\le y_0$. Pour $2\le k\le n$, posons $S=\sum_{i<k}(n-i)$. Les $k+1$ nombres $b,a_0,\ldots,a_{k-1}$ étant distincts, leur somme est au plus $n+1+S$. On obtient

$$
\begin{aligned}
\sum_{i<k}x_i
&=b\sum_{i<k}a_i+(n-b)a_0\\
&\le b(S+n+1-b)+(n-b)(n+1)\\
&=n(S+1)+(n-b)(n+b-S).
\end{aligned}
$$

Le dernier produit est nul si $b=n$. Sinon $S\ge 2n-1\ge n+b$. Dans les deux cas, la somme est au plus $n(S+1)=\sum_{i<k} y_i$. Cela prouve que $B$ domine toutes les affectations ayant $b\le n$.

## 4. Pourquoi l’égalité fixe toute la ligne

Si le poids $w_{k-1}$ est strictement supérieur à $w_k$, une égalité dans la comparaison pondérée impose l’égalité des sommes des $k$ premiers termes. Cela résulte directement de la décomposition de la section 2. Dans Lean, on retranche une unité aux $k$ premiers poids. La suite reste décroissante et positive au sens large. Les deux comparaisons, avec et sans cette unité, imposent l’égalité du préfixe.

Supposons d’abord que $b=n+1$ ou $b=n$. Dans le second cas les facteurs $n$ de la comparaison de la section 3 se simplifient. On compare donc les lignes directement à celles de $A$ ou de $B$. Avec le facteur $d=b$ choisi pour chacune des deux candidates, on a, pour $1\le k<n$,

$$
H_{k+1}-dH_k = Q_{k+1}-dQ_k
+\sum_{i=0}^{k-1}u_i(H_{k-i}-dH_{k-i-1})+u_kH_0>0.
$$

Le dernier terme est strictement positif. Les autres sont tous positifs ou nuls. Ainsi les poids décroissent strictement sauf peut-être entre les deux derniers, si $H_1=dH_0$. Pour $n\ge3$, la première baisse est stricte. Toute égalité impose alors que $a_0$ soit le premier terme de la ligne candidate. Il s’ensuit que $H_1$ vaut $2n$ ou $2(n+1)$, donc dépasse $d$. Tous les préfixes sont désormais imposés, ce qui détermine chaque entrée.

Enfin, si $b<n$, la majoration $nb^i\le bn^i$ de la section 3 est stricte au dernier indice $i=n-1$ dès que $n\ge3$. Le facteur restant vaut $a_{n-1}H_0>0$. Cette disposition ne peut donc pas égaler $B$.

## 5. Comparaison stricte des deux candidates

Prenons $P$ pour $B$ et $Q$ pour $A$. Dans (1), le terme d’indice zéro coûte $H_{n-1}$ à $A$. Pour $i\ge1$, le gain est

$$
(v_i-u_i)H_{n-1-i}=(n-i)((n+1)^i-n^i)H_{n-1-i}.
$$

**Une borne sur les permanents successifs.** Si les poids vérifient $u_{i+1}\le d u_i$, séparer le premier terme de la récurrence donne $P_{k+1}\le(u_0+d)P_k$. En effet les termes restants totalisent au plus $dP_k$.

* Pour $A$, on peut prendre $d=n$ car $(n+1)(n-i-1)\le n(n-i)$ pour $0\le i<n$.
* Pour $B$, on peut prendre $d=n-1$ car $n(n-i-1)\le(n-1)(n-i)$ et le premier poids est encore plus grand que $n$.

Dans les deux cas $u_0+d=2n$. Pour borner $(k+1)H_{k+1}$, on décompose chaque terme selon $k+1=j+(k+1-j)$. Dans la première partie on utilise $P_j\le2nP_{j-1}$ lorsque $j>0$, et dans la seconde on fait de même sur $Q$. Après décalage des indices,

$$
(k+1)H_{k+1}\le 2n\sum_{j=0}^k ((j+1)+(k-j+1))P_j Q_{k-j}
=2n(k+2)H_k.
$$

En multipliant ces inégalités pour les indices successifs, tous les facteurs intermédiaires se simplifient. On trouve

$$
(n-i)H_{n-1}\le n(2n)^i H_{n-1-i}\qquad (0\le i<n).
$$

**Cinq gains suffisent dès $n=9$.** En ne conservant que les cinq premiers gains, il suffit donc de démontrer

$$
\sum_{i=1}^{5}(2n)^{5-i}(n-i)^2 ((n+1)^i-n^i)>32n^6.
$$

Écrivons $n=9+k$. Le membre de gauche moins celui de droite est exactement

$$
25k^6+1110k^5+19738k^4+176369k^3+801169k^2+1563330k+505654.
$$

Tous ses coefficients sont strictement positifs. Le noyau de Lean vérifie cette comparaison en arithmétique entière. Pour la conjecture initiale il reste les tailles 7 et 8. La récurrence donne directement les écarts 7 518 et 59 547 135.

Les valeurs et les écarts des tailles 7 et 8 figurent déjà dans la table « Finite cases » de [McBratney](https://doi.org/10.5281/zenodo.25092096).

| $n$ | Permanent de $A$ | Permanent de $B$ |
|---|---:|---:|
| 6 | 1 293 244 | **1 347 343** |
| 7 | **46 313 751** | 46 306 233 |
| 8 | **1 911 086 344** | 1 851 539 209 |

Pour la classification complète, la même récurrence montre que $B$ l’emporte strictement pour les tailles 3 à 6. En taille 2, le permanent vaut $a_0^2+ba_1$. Les deux dispositions $a_0=3$ et $\{b,a_1\}=\{1,2\}$ donnent le maximum 11.

## 6. Combien perd-on si la sous-diagonale est plus petite ?

**Théorème.** Soit $M$ une matrice admissible dont la sous-diagonale vaut $b\le n$. Pour $n\ge8$, on a

$$
\frac{\operatorname{per}(A)-\operatorname{per}(M)}{n^n}
\ \ge\ \frac{59\,547\,135}{16\,777\,216}.
$$

L’égalité a lieu exactement pour $n=8$ et $M=B$. Le coefficient est donc optimal. Cette comparaison ne porte pas sur les réarrangements de la première ligne qui gardent $b=n+1$.

**Démonstration.** Pour $n\ge9$, on peut renforcer le calcul des cinq gains de la section 5. Si $F(k)$ est le polynôme de degré six obtenu dans cette section, on a

$$
\begin{aligned}
34F(k)-32(k+9)^6={}&818k^6+36\,012k^5+632\,212k^4\\
 &+5\,529\,986k^3+24\,090\,466k^2\\
 &+41\,815\,812k+186\,124>0.
\end{aligned}
$$

Les gains dépassent donc $\tfrac{35}{34}H_{n-1}$. Après déduction du coût et puisque $B$ domine $M$, il reste

$$
34\big(\operatorname{per}(A)-\operatorname{per}(M)\big)>H_{n-1}.
$$

Pour $n\ge11$, on minore chaque terme de $H_{n-1}$ à l’aide d’une seule récurrence auxiliaire. Soit $R_0=1$ et

$$
R_{k+1}=\sum_{i=0}^k 11^i\max(11-i,0)R_{k-i}.
$$

Ces poids servent uniquement à la comparaison. Divisés par $11^{i+1}$, ils valent $\max(1-i/11,0)$. Pour chacune des deux candidates, le poids d’indice $i$ divisé par $n^{i+1}$ vaut au moins $\max(1-i/n,0)$. Une induction dans la récurrence donne donc $P_k/n^k,Q_k/n^k\ge R_k/11^k$.

La suite $R_k/11^k$ est croissante au sens large grâce au premier terme de la récurrence. Les onze produits $R_i R_{10-i}$ pour $0\le i\le10$ ont pour minimum $4\,439\,531\,866\,000$, supérieur à $171\cdot11^{10}=4\,435\,299\,606\,771$. Il en résulte pour $i+j\ge10$ que $R_iR_j\ge171\cdot11^{i+j}$. On peut en effet diminuer les indices jusqu’à ce que leur somme soit 10. Chacun des $n$ termes de $H_{n-1}$ vaut donc au moins $171n^{n-1}$.

Ainsi, pour $n\ge11$, la perte dépasse $171n^n/34>5n^n$. La récurrence vérifie directement la borne $5n^n$ pour $n=9,10$. Il ne reste que la taille 8. D’après le tableau, la perte face à $B$ y est de $59\,547\,135$ et $8^8=16\,777\,216$. La section 4 exclut toute autre matrice admissible avec $b\le8$ atteignant le score de $B$.

## Correspondance avec Lean

* [Matrix.lean](../Conjectures/Matrix.lean) donne la matrice explicite et déduit sa récurrence de la somme sur les permutations de Mathlib.
* [Permanent.lean](../Conjectures/Permanent.lean) établit la réduction aux deux candidates, puis la comparaison stricte avec les lemmes `telescope`, `fiveBonuses` et `finalistStrict`.
* [Unique.lean](../Conjectures/Unique.lean) traite les cas d’égalité. `HT.uniqueMaximumPermanent` identifie les valeurs de toute la première ligne et de la sous-diagonale. `HT.existsUniqueOptimal` énonce l’unicité directement sur les matrices de Mathlib pour les tailles à partir de 3.
* [Margin.lean](../Conjectures/Margin.lean) donne la borne optimale, son témoin en taille 8 et la caractérisation du cas d’égalité.
