# Quelle disposition maximise le permanent ?

**Théorème.** Pour tout $n\ge 7$, la suite [A403328](https://oeis.org/A403328) est égale à [A403267](https://oeis.org/A403267). Le maximum est atteint en plaçant $n+1$ sous la diagonale principale puis $n,n-1,\ldots,1$ sur la première ligne.

[Stefano Spezia a défini les suites](https://github.com/oeis/oeisdata/blob/4b879c092d1032513473cedff0fd13570e1b8241/seq/A403/A403328.seq). Fatih Sik a formulé la conjecture le 10 décembre 2026 après des [calculs jusqu'à la taille 15](https://github.com/FatihSik/oeis/blob/520d9a50aa3cc1242ca787a2b99cddc9f1318094/A403325-hessenberg-toeplitz/README.md).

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

## 4. Comparaison finale

Prenons maintenant $P$ pour $B$ et $Q$ pour $A$. Dans (1), le terme d'indice 0 coûte $H_{n-1}$ à $A$. Tous les autres termes lui sont favorables, car

$$
v_i-u_i=(n-i)((n+1)^i-n^i)\qquad (i\ge 1).
$$

**Pour $n\ge20$, les indices 1, 2 et 3 suffisent.** Montrons d'abord que le coût ne peut pas croître trop vite. Posons $C=2(n+1)$. Dans chacune des deux suites de poids, la première valeur est au plus $n+1$ et chaque valeur suivante est au plus $n+1$ fois la précédente. En séparant le premier terme de la récurrence, cela donne $P_{k+1}\le CP_k$ et $Q_{k+1}\le CQ_k$ pour $0\le k<n$.

Dans $(k+1)H_{k+1}$, écrivons $k+1=j+(k+1-j)$ pour chaque terme. Pour la partie pondérée par $j$, on utilise $P_j\le CP_{j-1}$ quand $j>0$. Pour l'autre partie on utilise la même borne sur $Q$. Après décalage des indices,

$$
(k+1)H_{k+1}\le C\sum_{j=0}^k ((j+1)+(k-j+1))P_j Q_{k-j}
=C(k+2)H_k.
$$

Pour $n-4\le k\le n-2$, on a $4C(k+2)\le9n(k+1)$. En effet la différence vaut $nk-7n-8k-16$, positive dès $n\ge20$ et $k\ge16$. Donc $H_{n-1-i}\ge (4/(9n))^iH_{n-1}$ pour $1\le i\le3$.

Comme $(n+1)^i-n^i\ge i n^{i-1}$, ces trois termes rapportent à eux seuls au moins

$$
H_{n-1}\sum_{i=1}^{3}\left(1-\frac{i}{n}\right)i\left(\frac49\right)^i
\ \ge\ H_{n-1}\,\frac{1217}{1215}
\ >\ H_{n-1}.
$$

La fraction est la valeur de la somme en $n=20$. Chaque terme est ensuite croissant.

**Pour $7\le n\le19$**, il reste treize comparaisons entières entre $A$ et $B$, chacune donnée par la récurrence de la section 2. Elles sont effectuées dans le noyau de Lean par `HT.finalist` et reproductibles dans [verify.py](../verify.py). Le changement de gagnant se voit aux deux tailles voisines.

| $n$ | Permanent de $A$ | Permanent de $B$ |
|---|---:|---:|
| 6 | 1 293 244 | **1 347 343** |
| 7 | **46 313 751** | 46 306 233 |

Cela démontre le maximum pour tout $n\ge7$. La preuve ne revendique pas l'unicité de la disposition optimale.

## Correspondance avec Lean

* [Matrix.lean](../Conjectures/Matrix.lean) donne la matrice explicite et déduit sa récurrence de `Matrix.permanent`, défini par la somme sur les permutations.
* [Permanent.lean](../Conjectures/Permanent.lean) démontre (1) sous la forme `compare`, la réduction par `topCase` et `lowerCase`, puis la comparaison finale par `hgrowth`, `firstThree`, `big` et `finalist`.
* `HT.maximumPermanent` démontre à la fois que la disposition annoncée est admissible et qu'elle domine toute autre disposition admissible.
