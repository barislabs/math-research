# Three-radius covers by joining small tree blocks

For a positive integer $W$, take a connected graph with uniform
vertex delay $W$. Under the conditions below it burns by round $3W$.
We construct a cover of a spanning tree by at most $W$ closed balls
of each radius 2, 1 and 0. Distances can only decrease in the graph.
The burning conclusion follows from [Yu, Proposition 2.1](https://arxiv.org/pdf/2612.24508v1#page=3).

## Conditions

Let $f=\lfloor W/4\rfloor$. Assume at most $8W+f$ vertices.
The proof concerns the following decomposition, which need not exist.

1. Root the tree and remove an inclusion-minimal full descendant
   subtree of order at least four. Repeat on the remaining tree, with
   rerooting allowed. Require exactly $W$ such removals (peels) and a
   connected remainder of order $N$.
2. In each peel put a radius-two ball at the root. If the peel is a single
   three-edge arm from the root with at most one extra leaf at the root,
   put the centre one edge along the arm instead. Let the debt $d_i$
   count vertices missed inside peel $i$ by its own ball.
   Require $D=\sum_i d_i>W$.
3. A peel is eligible if $d_i\ge2$ and its order is at most $3d_i+2$.
   Each child subtree has at most three vertices, so only three-edge
   arms contribute misses. An eligible peel has $d_i$ such arms and
   at most one extra root leaf. Shift its centre one edge along one arm
   and centre a radius-one ball two edges from the root on each other arm. This covers
   the peel and spends $d_i-1$ radius-one balls. A pure two-arm peel
   consists of the root and just two three-edge arms.

These rules follow the earlier [peel argument](../eight/PROOF.md)
and [shift construction](../peel-path/PROOF.md).

Shift an inclusion-maximal set of $s$ eligible peels with total
shifted debt at most $D-W$. Write $y$ for the unused allowance
and require $y\in\{0,1\}$. There are $W+y$ remaining misses.
We have spent $S=D-W-y-s$ radius-one balls. Define $R=W-S-y$
and assume $\lambda=R-W+f=5$. Keep all $R+y$ remaining radius-one
balls available for the construction.

Suppose the remainder partitions into $q\ge2$ connected order-four subtrees,
with at most one additional connected order-three subtree. Let

$$
k=\left\lfloor \frac{N-2R-2y}{2}\right\rfloor.
$$

The two reductions below apply when the floor-shift budgets
$(R-k,y+2k)$ are $(q-1,q+1)$ with no order-three block, or
$(q,q+1)$ with one order-three block. Assume $k\ge1$, at least
$k-1+y$ unshifted eligible pure two-arm peels, and an unshifted
debt-zero four-vertex donor peel. Require $q-1\le W$ so the remaining
singleton budget fits inside the original budget.

## Cover construction

Perform $k-1+y$ further pure two-arm shifts. Each consumes one
radius-one ball and removes two local misses. Pay all remaining
local misses with singletons. The leftover radius-one and singleton
budgets become $(R-k+1,y+2(k-1))$. The original radius-two cover of
the donor can now be replaced by one radius-one ball and one singleton.
Indeed, every four-vertex tree is a star or a path, so one radius-one
ball covers at least three vertices. Use the released radius-two ball
on the remainder.

If there is no order-three block, connectivity ensures two adjacent
order-four blocks. Cover those two by one radius-two and one radius-one
ball and cover each other order-four block by one radius-one ball and
one singleton. Including the donor replacement spends
$(q,q-1)$, with the released radius-two ball used once.

If there is an order-three block and adjacent order-four blocks
exist, proceed as above and spend a radius-one ball on the order-three
block. The expenditure is $(q+1,q-1)$. Otherwise every order-four
block is attached to the order-three block in the contracted tree.
For $q\ge2$, take two order-four blocks and the order-three block as
one connected unit. Cover it with the released radius-two ball and two
radius-one balls. Including every other block and the donor gives the
same expenditure $(q+1,q-1)$.

The local join claims are exhaustively checked for both order-four
tree shapes and all attachment ports. There are 64 adjacent
two-block graphs and 576 graphs with the order-three separator.
The exact integer verifier independently checks the balls, graph
edges, complete coverage, and every radius cost. It also rebinds
all 640 graphs to their labelled shapes and attachment ports.

If all order-four blocks are paths, the floor-shift allocation
cannot cover the isolated block list. The total ball budget equals
the sum of the minimum numbers of local balls. Every order-four
path must therefore get two balls, at least one of radius one.
The order-three path, when present, must get a radius-one ball.
Both floor budgets are short by one in this count. The obstruction
concerns the isolated block allocation, including when the actual
remainder is connected.

The twelve full examples have order $8W+f$ and cover all four residues of $W$
from 24 to 31. The order-three separator is tested in both residue
classes where it enters the construction. The argument still
requires the specified floor budgets, enough unshifted two-arm peels,
a four-vertex debt-zero donor, and a remainder with the stated
connected partition. It leaves the general high-debt case, including
$y\ge2$ and trees without the required resources or partition, open.

## Reproduce the checks

Run the standard-library Python verifier with assertions enabled.

Tested with Python 3.12.14. The first command uses GNU coreutils.

    sha256sum --strict -c SOURCE.SHA256SUMS
    python3 -B check.py

The 640 labelled local graphs cover every shape and attachment-port
choice in the two join statements. The 12 example trees are separate
finite witnesses. Local IDs determine the labelled graphs. Full example IDs fix the
budget and the remainder template. The checker validates peel attachments,
recomputes the initial selection and checks eligibility and disjointness
of the extra shifts and the donor. Separately it verifies the supplied
balls, integer centres, radii, costs and coverage. It does not reconstruct
those balls from the listed choices of shifts or donor.
The checker leaves the source files intact.

## Credit

Research direction by Baris Ari · BarisLabs. Codex GPT-6.2 Sol
developed the conditional reduction and its witnesses. Codex GPT-6.3
Astra contributed the four-path pair argument and checked the proof. This is AI review. There is
no Lean formalisation or human review. The cover formulation is
from Yu, Proposition 2.1. [arXiv:2612.24508v1](https://arxiv.org/abs/2612.24508v1)

Original software follows the project's [Apache-2.0 licence](../../LICENSE).
Original text is licensed under [CC BY 4.0](../../CREDITS.md#licences).
