# Deux polyominos de même covariogramme pour chaque aire à partir de 32

**Théorème.** Pour tout entier $n\ge32$, il existe deux polyominos de $n$ cases ayant le même nombre de recouvrements pour chaque déplacement du quadrillage. Aucune translation, rotation ou réflexion ne les superpose. Ce résultat vaut aussi pour $20,21,22,24,25,26,27,28$ et $30$.

La [question A402915](https://oeis.org/A402915) exclut seulement les translations et les demi-tours suivis d’une translation. Le théorème est donc plus fort que la positivité de $a(n)$. En particulier, chaque nombre premier $p\ge37$ donne un contre-exemple à la factorisation proposée. Les cinq aires $22,26,34,37,38$ la réfutent aussi directement. Nous ne savons pas déduire de cette construction ce qui se passe en $19,23,29,31$. Ni 22 ni 32 ne sont annoncés comme minimaux.

## Un contre-exemple de 22 cases

Chaque dièse est une case. Les colonnes et les rangées commencent à zéro.

~~~text
P             Q
........##    ........##
....#..##.    ......#.##
..#.####..    ....#####.
.######...    ..######..
###.......    .##...#...
###.......    ###.......
~~~

Les deux formes sont connexes par les côtés. Leurs rectangles englobants mesurent 10 sur 6, ce qui exclut l’échange des axes. La première rangée contient deux cases et la dernière trois, ce qui exclut l’inversion du haut et du bas. Une réflexion gauche-droite enverrait les deux cases du haut à gauche. Enfin, la deuxième rangée diffère entre les deux figures.

Pour vérifier les recouvrements à la main, codons la case $(i,j)$ par $x^iy^j$. Posons

$$
\begin{aligned}
F &= x^4(1+x)+y(x^2+xy+y^2)(1+x+x^2),\\
h &= x^4+(1-x)y+y^2,\\
g &= x^4+(x^4-x^3)y+y^2.
\end{aligned}
$$

Le développement donne les dessins $P=Fh$ et $Q=Fg$. Si $D^*(x,y)=D(x^{-1},y^{-1})$, alors $g=x^4y^2h^*$ et donc $PP^*=QQ^*$. Le coefficient de chaque monôme compte les couples ordonnés de cases ayant la différence indiquée par ses exposants. Comme $22=2\cdot11$, aucun produit de deux entiers au moins égaux à 3 ne donne cette aire.

Lean contrôle les deux ensembles directement, indépendamment de cette factorisation. Les [certificats individuels](../Conjectures/Small.lean) contiennent les listes de cases dans un ordre qui permet de construire chaque forme en ajoutant une case adjacente à la fois. Pour exclure une symétrie suivie d’une translation, on fixe une case de la première forme et on examine toutes ses images possibles dans la seconde.

## Une étape qui se répète indéfiniment

Les [sept paires de départ](../Conjectures/Seeds.lean) ont pour aires 34, 35, 36, 44, 45, 46 et 47. Leurs premières rangées $U$ et $V$ sont toujours les suivantes.

~~~text
U  ###.......####
V  ####.......###
~~~

On translate les deux formes du même vecteur $(e,1)$, où $e$ est un entier compris entre $-2$ et $2$. Puis on remet $U$ et $V$ à la hauteur zéro. On gagne sept cases sans recouvrir les précédentes. Chaque bloc horizontal contient au moins trois cases et touche donc son prédécesseur par un côté, même avec le décalage maximal.

**Pourquoi le covariogramme reste identique.** Notons $D(S,T)$ la liste avec multiplicités des différences $s-t$ pour $s\in S$, $t\in T$. Le noyau de Lean vérifie, à permutation près, les trois identités suivantes pour chaque paire de départ.

$$
D(P,P)=D(Q,Q),\qquad D(U,P)=D(V,Q),\qquad D(P,U)=D(Q,V).
$$

On a aussi $D(U,U)=D(V,V)$ puisque les bandes sont images miroir sur une droite. Quand on ajoute une rangée, chaque nouvelle liste de différences se décompose en blocs selon l’origine des deux cases. Chaque bloc est l’une des quatre listes ci-dessus, décalée du même vecteur des deux côtés. Les trois identités sont donc conservées. C’est le lemme [Matched.extend_pair](../Conjectures/Growth.lean).

Pour atteindre 41, 42 et 43, on commence par ajouter une rangée avec $e=2$ aux aires 34, 35 et 36. Les sept aires de 41 à 47 permettent alors d’atteindre tout $n\ge41$ par additions de 7. Les neuf aires de 32 à 40 ont des certificats individuels.

## Exclure les huit symétries

Pour obtenir une paire non superposable, on choisit toujours $e=2$. Les sept points de départ de 41 à 47 vérifient les conditions géométriques suivantes. Elles sont conservées à chaque extension.

* La seconde forme est entre les hauteurs $0$ et $y$, avec $y>0$. La première a deux cases $(x,y)$ et $(z,y)$ telles que $z-x>13$ et $z>y$.
* Pour toute case $(u,y)$ de la seconde forme, on a $u+z>13$.

En effet, $x,z,u$ augmentent de 2 et $y$ de 1. Une symétrie qui échange les axes est impossible, car la distance horizontale de l’origine à $(z,y)$ dépasse la hauteur disponible. Une inversion du haut et du bas enverrait les deux cases écartées de plus de 13 sur la rangée zéro, dont les abscisses vont de 0 à 13. Une réflexion gauche-droite conservant les hauteurs devrait envoyer $z$ sur $13-z$, ce que la seconde condition exclut. Une translation seule ne peut envoyer $U$ sur $V$.

La [preuve des symétries](../Conjectures/Symmetry.lean) traite les huit orientations. Le [théorème général](../Conjectures/Family.lean) en déduit aussi des contre-exemples d’aire première arbitrairement grande par le théorème d’Euclide.

## Combien de formes ont un partenaire ?

**Borne exponentielle.** Pour toute aire $n\ge41$, on a

$$
a(n)\ \ge\ 2\cdot5^{\lfloor(n-41)/7\rfloor}.
$$

Ainsi, à 62 cases, il y a au moins 250 formes libres ayant un partenaire. Les différentes paires peuvent avoir des covariogrammes différents.

On part de la paire d’aire $n-7k$ comprise entre 41 et 47, avec $k=\lfloor(n-41)/7\rfloor$. On laisse les cinq décalages libres à chaque étape. Chaque forme possède un partenaire au sens de l’OEIS. La différence entre les bandes exclut une translation seule et la largeur de la rangée opposée exclut un demi-tour. Il reste à prouver que les $2\cdot5^k$ formes ainsi obtenues représentent autant de classes libres.

**À axes et sens fixés.** La case la plus à gauche de la rangée zéro fixe l’origine. Cette rangée identifie le membre de la paire. La prochaine rangée révèle le dernier décalage par son abscisse minimale. On retire la rangée zéro et on recommence. Cela donne déjà $2\cdot5^k$ formes distinctes à translation près. En divisant par huit on aurait une première borne, mais on peut éviter toute perte.

**Si les axes gardent leur rôle.** La dernière rangée de chaque forme a une portée strictement supérieure à 13. On ne peut donc pas inverser haut et bas. Une réflexion gauche-droite devrait être $x\mapsto13-x$ à cause de la rangée zéro. Les extrémités de la rangée suivante imposent alors des décalages opposés. En retirant la rangée zéro et en recentrant, on retrouve la même réflexion entre les deux formes précédentes. En remontant jusqu’au départ, on obtient une impossibilité. En effet, pour une aire de départ fixée, les deux formes ont les mêmes abscisses extrêmes $x,z$ sur leur dernière rangée et $x+z>13$. La réflexion enverrait $z$ strictement à gauche de $x$.

**Si les axes s’échangent.** Les [deux propriétés locales](../Conjectures/Regular.lean) suivantes valent sur les quatorze formes de départ et se conservent lors de chaque extension.

1. Toute case appartient à un groupe de trois cases consécutives sur sa rangée.
2. Dès qu’il existe une rangée plus loin dans un sens vertical donné, la rangée immédiatement voisine dans ce sens contient une case à distance horizontale au plus deux de la case considérée.

La première propriété se conserve car les blocs des bandes ont au moins trois cases. Pour la seconde, entre les deux rangées les plus récentes, les cases correspondantes sont à distance horizontale au plus deux.

Supposons qu’en échangeant les axes d’une forme on obtienne une seconde forme construite. La première doit avoir une étendue verticale d’au moins 13 puisque la rangée zéro de la seconde va de 0 à 13. Or sa hauteur en unités de déplacement est $3+k$. En particulier $k\ge2$, donc les trois premières rangées de la seconde forme sont des copies décalées de la même bande.

Dans la seconde forme, la propriété 1 devient verticale. À partir de $(0,0)$ et $(13,0)$, elle impose les abscisses 0 et 13 aux hauteurs 1 et 2. Comme chaque bande a une portée de 13, les trois bandes sont parfaitement alignées. Soit $j=2$ pour $U$ et $j=3$ pour $V$. La propriété 2, devenue horizontale, impose à partir de $(j,0)$ une case d’abscisse $j+1$ et d’ordonnée 0, 1 ou 2, puisque la forme s’étend jusqu’à la colonne 13. Or cette colonne $j+1$ tombe dans le trou des trois bandes. C’est la contradiction voulue.

La preuve de [freeLowerBound](../Conjectures/FreeBound.lean) s’applique à tout système de $m$ représentants couvrant les polyominos admissibles à translation, rotation et réflexion près. L’[injection](../Conjectures/Orientations.lean) envoie les codes des formes sur des représentants nécessairement distincts. Il en résulte $2\cdot5^k\le m$, sans supposer de convention de classement des formes.

## Vérification et portée

Les [contrôles Python](../verify_extensions.py) relisent les coordonnées Lean, vérifient les 18 paires individuelles et les 2 184 formes libres des 1 092 paires obtenues avec zéro à trois décalages, puis testent les huit symétries pour un exemple par aire de 41 à 150. Le passage à toutes les aires repose sur l’induction vérifiée par Lean.

La [paire de 41 cases publiée précédemment](polyominos.md) reste un exemple distinct. Le retournement d’un facteur est classique, voir [Rosenblatt et Seymour](https://doi.org/10.1137/0603035). Les résultats ci-dessus ne revendiquent aucune priorité.
