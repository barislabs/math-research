# A three-delay covering bound

Every connected graph on at most ⌊31W/4⌋ + 1 vertices admits a cover by at most W balls of each radius 2, 1, and 0. Here W is a positive integer. Work in a spanning tree, whose distances are at least the distances in the graph. Yu's radius-ball formulation turns the cover into a schedule burning by time 3W. The least order of an obstruction is at least ⌊31W/4⌋ + 2. [Yu, Proposition 2.1](https://arxiv.org/pdf/2612.24508v1)

## Unequal budgets for radii 1 and 0

Let R and B be nonnegative integers. A tree of order N is coverable by R radius-one and B singleton balls under the three conditions

    N ≤ 3R+B,    N ≤ 2R+2B,    4N ≤ 10R+5B+4.

If R=0 use the singletons. With R>0, orders one and two take one radius-one ball.

Root the tree and repeatedly remove an inclusion-minimal full descendant subtree of order at least three. Each child subtree has order one or two. Attach any one- or two-vertex remainder to the last removed root. For a block of order three, centre the path at its middle. Each block now has a root and short or length-two arms. If there are at least R blocks, use any R roots. They cover at least 3R vertices. The first bound supplies enough singletons.

Otherwise select all roots. A block without short arms is pure and has b≥2 length-two arms. Visit pure blocks in increasing b. Where the budget permits, replace the visited root by its b middle vertices, at an extra cost of b−1 centres.

If every replacement fits, chosen centres plus local misses total at most N/2. A completed pure block contributes b, and a block with l≥1 short arms contributes 1+b ≤ (1+l+2b)/2. Use spare centres on missed vertices. The second bound gives at most B misses.

If the first unaffordable pure block has a arms, spend the h remaining centres on distinct middle vertices there, where 0≤h≤a−2. Give a block of order s with k centres and u local misses the charge C=ak+(a−1)u. The margin a²s−(2a+1)C is a(a−b) for a completed pure block, (a+1)(b−a) for an untouched pure block and (a+1)b−a+a²(l−1) for a block with short arms. Each margin is nonnegative. The partial block has s=2a+1 and C=a²+h. Thus the total number M of local misses satisfies

    (a−1)(M−B) ≤ a²N/(2a+1) − aR − (a−1)B + h.

Set g(x)=2R+2B−N+(R−B)x−Bx². The second and third bounds give g(0)≥0 and g(1/2)≥−1. Concavity gives g(1/a)≥−2/a. The terms before h on the right are −a²g(1/a)/(2a+1) ≤ 2a/(2a+1) < 1. With h≤a−2, integrality gives M≤B. All counts are within blocks. The argument extends the prior two-delay charge method to unequal budgets.

## Radius-two blocks

Repeatedly peel an inclusion-minimal full descendant subtree of order at least four. Stop after W removals or when fewer than four vertices remain. Each child subtree of a removed root has at most three vertices. Only a three-vertex path attached at an endpoint extends beyond radius two. The removed root covers all vertices within distance two, leaving one leaf for each length-three arm. If the block consists of the root, one length-three arm and at most one extra leaf at the root, moving the centre to the first arm vertex covers the whole block. With one uncovered leaf in any other block the root covers at least five vertices. For a block with d local misses and C covered vertices the resulting counts satisfy C≥4+d/2 and C≥1+2d.

If the root has exactly d=2 or 3 disjoint length-three arms and no others, move the radius-two centre to the first vertex on one arm. It covers that arm, the root and the first vertex of every other arm. The remaining d−1 pairs each take one radius-one centre. This saves one ball against individually repairing the original d misses.

Write n for the original order, k for the number of removed blocks, D for the total local misses before shifts and N for the order of the remainder. Throughout, n≤⌊31W/4⌋+1≤8W.

### Exactly W blocks

Let p count pure two-arm blocks. Every other block has at least 4+2d vertices. For d=0 or 1 use the local counts above. A non-pure block with d=2 has at least one extra vertex beyond its two arms. For d≥3 use at least 1+3d. A pure two-arm block has one vertex fewer than 4+2d. Hence p≥4W+2D+N−n.

Set X=N−4W+2D and q=max(0,⌈X/2⌉). When X>0, p≥X≥q. The bound C≥4+d/2 gives N≤4W−3D/2, hence X≤D/2. If q>0 then D≥2, so the integral X is at most D−1. Therefore 2q≤D. Shift q pure two-arm blocks, spending q radius-one balls and leaving D−2q debts.

If D−2q>W, use W singletons and D−2q−W radius-one balls on these debts. The remaining 2W−D+q radius-one balls suffice since N≤4W−2D+2q. A connected tree of order at least two is dominated by its smaller bipartition side, and the bound leaves a radius-one ball when N=1.

If D−2q≤W, repair the debts by singletons. The remaining budgets are R=W−q and B=W−D+2q. The choice of q gives N≤2R+2B. The bound N≤4W−3D/2 and q≤D/2 give N≤3R+B. Finally n≤31W/4+1 gives 4N≤15W+4−6D≤10R+5B+4. Apply the unequal-budget lemma.

### Fewer than W blocks

Write r=W−k≥1 and let δ be 1 if N>0 and 0 otherwise. The remainder has order at most three. Reserve δ radius-two balls for it. If y=D+δ−2W−r≤0, cover the D debts individually.

When y>0, D≥2W+r+1−δ. The size inequality k+3D+N≤n≤8W gives

    3y ≤ W−2r+3δ−N ≤ W,    2r+N ≤ W.

The second bound uses 3y≥3 and δ≤1. Let m count pure two- and three-arm blocks. All other blocks have size at least 3+5d/2, by the local choices for d=0,1,2,3 and the bound 1+3d for d≥4. Each counted block falls short of this bound by at most one. Thus m≥3k+5D/2+N−n. In particular,

    m−y ≥ 3D/2−11W/4−2r+N−δ−1
        ≥ W/4−r/2+N−δ−1.

If N>0, the last quantity is at least N/4+N−2>−1. If N=0, the stronger D≥2W+r+1 adds 3/2 to the last lower bound and makes it nonnegative. In both cases m≥y by integrality.

Shift y counted blocks. This uses at most 2y≤W radius-one balls, and saves one ball per shift. The remaining balls cover all remaining individual debts.

## Verification and context

The checker constructs centres, checks the three budgets and verifies coverage by distances. It compares against exact ball unions on labelled trees through order six. Explicit witnesses include a complete pure replacement under unequal budgets, the relaxed partial branch, odd X, remainder orders zero and one, and the extra vertex beyond the earlier bound. A separate distance calculation checks those witnesses.

[Our two-delay proof](../NOTE.md) gives the block-charge method. Yu's two-arm examples provide an upper bound, and the exact threshold remains open here. Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and GPT-6.3 Astra developed and checked the argument. Review to date is by agents. Lean formalisation and human peer review are outstanding. We make no priority claim. [Yu, Theorem 1.3 and §3.2](https://arxiv.org/pdf/2612.24508v1)
