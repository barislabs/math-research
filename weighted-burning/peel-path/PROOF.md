# Three-radius covers after the radius-two peel

Let $W\ge1$ be an integer and $f=\lfloor W/2\rfloor$. Let $T$ be a
nonempty tree of order at most $8W+f$. Root the current tree and
remove a full descendant subtree of order at least four whose
child subtrees all have order at most three. Repeat until there
are $W$ peels or fewer than four vertices remain. The root may be
chosen again at each step. Let $k$ be the number of peels.

There is a cover by at most $W$ closed balls of each radius
$0,1,2$ if $k=W$ and the remainder is a path, allowing the empty
path, or if $k<W$ and the remainder has order at most three. The
condition is on the remainder. The original tree can have many
branch vertices. Distances in a connected graph are no greater than
distances in its spanning tree, so the same centres also cover
the graph whenever that spanning tree admits such a decomposition.

For peel $i$ let $s_i$ be its order and $d_i$ its local misses
under the original centre. Write $D=\sum_i d_i$,
$L=\sum_i(s_i-4)$ and $F=\sum_i(s_i-1-3d_i)$.
Each minimal full descendant peel has child subtrees of order
at most three. A length-three arm is the only child that can
contribute a miss. The local rules in the [radius-two peel proof](../eight/PROOF.md)
give $L\ge3D/2$ and $s_i\ge1+3d_i$. An eligible peel has
$d_i\ge2$ and $s_i\le3d_i+2$. Such a peel consists of its root,
$d_i$ length-three arms and at most one extra root leaf. Shift
its radius-two centre to the first vertex of one arm and place
a radius-one ball at the middle vertex of every other arm.
This spends $d_i-1$ radius-one balls and covers the whole peel.
Each $d_i=0$ contributes at least three to $F$. Each ineligible
peel with $d_i>0$ contributes at least two. For $d_i=1$ this uses
the original centre rule, which shifts away the miss whenever
there are at most five vertices.

## Exactly W peels and a path remainder

Write $N$ for the path order and $K$ for the number of order-four
peels. When $D\le W$, take $a=\max(0,f+D-L)$. The inequality
$L-D\ge W-K$ gives $a\le K$. Also $2D-L\le D/2\le W-f$, giving
$a\le W-D$. On $a$ order-four peels replace the old radius-two
ball with a radius-one ball and at most one singleton. Pay the
original $D$ remaining misses as singletons. The spare radii
2, 1 and 0 have path interval capacity
$5a+3(W-a)+(W-a-D)=4W+a-D\ge N$. A path uses consecutive
intervals of those lengths, truncated on its last interval.

When $D>W$, shift a maximal eligible subset with total $d_i$
at most $D-W$. Let $p$ count selected peels and let $y$ be the
unused part of that budget. Let $z$ count all $d_i=0$ peels,
$r$ the ineligible positive-miss peels, and $m$ the unselected
eligible peels. The remaining sum of $d_i-1$ over positive-miss
peels is $p+z+y$. Each unselected eligible $d_i>y$ and $d_i\ge2$,
so $m\le p+z+1$. Therefore
$F+3p\ge3z+2r+3p\ge\lceil3(W-1)/2\rceil\ge W+f-1$.
Pay the remaining $W+y$ misses with $W$ singletons and $y$
radius-one balls. The shifts themselves spend $D-W-y-p$ radius-one
balls, leaving $R=2W-D+p$ after those debt payments.
Since $N\le7W+f-3D-F$, it follows that $N\le3R+1$. This also
gives $R\ge0$.

If $N\le3R$, consecutive triples cover the path. Otherwise
$N=3R+1$ and $m=p+z+1$, because $m\le p+z$ would imply
$F+3p\ge3W/2$. Some unselected eligible peel has $d_i=y+1$:
if all had $d_i\ge y+2$, their contribution would be at
least $m(y+1)>p+z+y$. Shift that extra peel with the $y$
radius-one balls previously charged to the debt. The debt
is now $W-1$, so $R$ radius-one balls and one spare singleton
cover the path. This includes the small positive values of $W$.

## Fewer than W peels

If $k=0$, the order is at most three and one radius-two ball
covers the tree. Now let $0<k<W$, $r=W-k$, and let $N\le3$ be
the remaining order. Set $\delta=[N\ge2]$. If $N=1$, the root
of the last peel is adjacent to the remaining vertex. Its
radius-two ball covers that vertex whether its centre stays
at the root or moves one edge towards an arm. Reserve one
radius-two ball only when $N\ge2$.

Set $q=D+\delta-2W-r$. If $q\le0$, the $W$ singletons and
$W+r-\delta$ available positive-radius balls suffice to cover
the $D$ misses individually. Suppose $q>0$, and let $e$ be
the number of eligible peels. The inequalities
$F\ge2(k-e)$ and $k+3D+F+N\le8W+f$ give

$$
2e\ge W-f+3q-\beta,\qquad
3q\le W+f-2r+\beta,\qquad
\beta=3\delta-N\le1.
$$

Because $r\ge1$ and $f=\lfloor W/2\rfloor$, the second bound
gives $q\le W-f-1$. The first then gives $e\ge2q$.
Shift the $q$ eligible peels of smallest $d_i$. Their total
$x=\sum d_i$ is at most $qD/e\le D/2\le D-W$.

In each shifted peel, the new radius-two ball covers the whole
first arm and the first vertex of every other arm. Each of its
other $d_i-1$ arms has one uncovered pair, covered by a ball of
radius at least one centred at the middle vertex. There are
$x-q$ such pairs and $D-x$ individual misses in unshifted
peels. Use $W$ singletons on individual misses. The remaining
pairs and individual misses need exactly

$$
(x-q)+(D-x-W)=D-q-W=W+r-\delta
$$

positive-radius balls. They can use any of the $W$ radius-one
balls and $r-\delta$ spare radius-two balls. The reserved
ball, when used, covers the connected remainder of order two
or three.
