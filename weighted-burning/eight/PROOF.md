# An 8W bound for three radii

Every connected graph on at most 8W vertices has a cover by at most W
balls of each radius 2, 1 and 0, for a positive integer W. It suffices
to work in a spanning tree. Distances in the graph are at most the
corresponding tree distances.

## The unequal-budget lemma

Suppose the connected remainder has order N and the budgets for
radii 1 and 0 are R and B. We use the earlier sufficient inequalities
N ≤ 3R+B, N ≤ 2R+2B and 4N ≤ 10R+5B+4 in a form that allows a
list of disjoint blocks. For N≤2 handle the remainder directly.
Otherwise peel inclusion-minimal full descendant subtrees of order
at least three until at most two vertices remain. Attach that
remainder to the last removed root before choosing the centre of
any order-three block. Each block has a root, l short arms and b
length-two arms. A block with no short arm is called pure and has
b≥2. These local descriptions apply independently when some whole
blocks have been removed from the list.

If there are at least R blocks, their R chosen roots cover at least
3R vertices. If there are fewer, start with every root. Visit pure
blocks in increasing b and replace a root with its b middle
vertices when the additional b−1 centres fit. When all replacements
fit, each pure block contributes b to the sum of centres and
uncovered vertices. Each other block contributes 1+b, at most half
its order. The second inequality pays for the misses after using
spare centres. In particular, a list without pure blocks needs only
the first two inequalities.

If the first unaffordable pure block has a arms, use the h remaining
centres on different middle vertices of that block, with 0≤h≤a−2.
Charge C=ak+(a−1)u for a block with k centres and u misses. The
margin a²s−(2a+1)C for block order s is a(a−b) for completed pure
blocks, (a+1)(b−a) for untouched pure blocks and
(a+1)b−a+a²(l−1) for blocks with a short arm. These are nonnegative.
The partial block has order 2a+1 and charge a²+h. Thus for the
total misses M,

    (a−1)(M−B) ≤ a²N/(2a+1) − aR − (a−1)B + h.

The quadratic g(x)=2R+2B−N+(R−B)x−Bx² is concave. The second
inequality gives g(0)≥0 and the third gives g(1/2)≥−1.
Consequently g(1/a)≥−2/a. The expression preceding h is
−a²g(1/a)/(2a+1)<1. As h≤a−2 and M is integral, M≤B.
The small-order and zero-budget cases follow directly from the
first two inequalities. This proves the form of the lemma used below.

## The radius-two peel

Peel inclusion-minimal full descendant subtrees of order at least
four. Stop after W blocks or at remainder order at most three.
Every child subtree of the root of a removed block has order at most
three. Only a length-three arm extends beyond radius two. If the block
consists only of the root, one length-three arm and at most one extra
leaf at the root, shifting the centre to the first vertex covers
the whole block. Use the root in
all other cases. With d local misses and C covered vertices, these
choices give C≥4+d/2 and C≥1+2d. In particular, d=1 leaves at least
five vertices covered. Let k be the number of removed blocks, D the
sum of misses, N the remainder order, and n≤8W the original order.

A block with d≥2 length-three arms and at most one other vertex
besides the root and those arms can shift its radius-two centre to
the first vertex of one arm. A possible extra root leaf is then
still covered. Each other arm has an outstanding pair covered by
one radius-one ball at its middle vertex. This spends d−1 balls
and removes d debts, saving one ball.

## Exactly W blocks

Here a pure two-arm peel consists just of the root and two
length-three arms, so has order seven. Every other block has order
at least 4+2d, using the preceding local bounds and the
1+3d lower bound for d≥3. Thus if p counts pure two-arm blocks,
p≥4W+2D+N−n. Put X=N−4W+2D and q=max(0,ceil(X/2)).
If q>0 then p≥X≥q. The local bound C≥4+d/2 gives N≤4W−3D/2.
It follows that X≤D/2 and 2q≤D, including integer rounding.
Shift q pure two-arm blocks, using q radius-one balls.

If D−2q>W, spend W singletons and D−2q−W radius-one balls on
the debts. The remaining R=2W−D+q radius-one balls suffice because
N≤2R. For N≥2 use the smaller bipartition side of the remainder.
For N=1 the inequality supplies a ball.

Otherwise pay the debts with singletons. The remaining budgets are
R=W−q and B=W−D+2q. The definition of q gives N≤2R+2B, and
N≤4W−3D/2 gives N≤3R+B. Let δ=4N−15W+5D−4, the amount by
which the third unequal-budget inequality fails. If δ≤0 apply
the lemma directly.

For δ>0, let σ=4W−N−3D/2≥0. Then δ=W−D−4−4σ, so W−D≥5.
At most D peeled blocks have positive d. The number of blocks
with d=0 and order above four is at most σ, since each contributes
at least one above the lower bound 4+3d/2. Thus at least W−D−σ
peeled blocks have order four. This is more than 3(W−D)/4.
Put t=ceil(δ/5). There are at least t order-four peels, and
R,B≥W−D≥t.

Decompose the connected remainder into the lemma's local radius-one
blocks. Swap up to t of its pure blocks with order-four peels.
A pure block is entirely covered by a radius-two ball at its root.
An order-four tree is coverable with one radius-one ball and one
singleton. For each swap, the pending order drops by at least five
and each remaining budget drops by one. The two lower inequalities
are preserved. The third inequality's deficit drops by at least
20−15=5 per swap. If t swaps occur, this repairs the deficit. If the
pure blocks run out earlier, the no-pure form of the lemma applies.
Use the existing list of local blocks after the swaps, preserving
the original remainder attachment. No repartition of a disconnected
forest is needed.

## Fewer than W blocks

Set r=W−k≥1 and δ=1 if N>0, otherwise δ=0. Reserve δ radius-two
balls for the small remainder. When D+δ≤2W+r, cover all debts
individually with the remaining balls. Otherwise set
y=D+δ−2W−r≥1. The size inequality k+3D+N≤8W gives

    3y ≤ W−2r+3δ−N ≤ W.

An eligible block consists only of its root, d length-three arms
with d in {2,3,4}, and at most one extra leaf at the root.
Its order falls short of (7+5d)/2
by at most 3/2. Every noneligible block has order at least
(7+5d)/2. For d=0,1 this uses the order bounds four and six.
For d=2,3,4 a noneligible block has at least two extra vertices.
For d≥5 use 1+3d. If m counts eligible blocks, summing gives
3m≥7k+5D+2N−16W. Substitution and the preceding bound on 3y give

    3(m−y) ≥ W−2r+2y+2N−5δ ≥ 5y+3N−8δ ≥ 0.

The last inequality uses y≥1 and N≥1 when δ=1. Shift y
eligible blocks, requiring at most 3y radius-one balls. Every shift
saves one debt payment. The remaining balls suffice for all
outstanding individual debts. This finishes the cover.
