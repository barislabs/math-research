# The two-delay burning threshold

For a finite simple connected graph with uniform positive integer delay $W$, the least order admitting burning time greater than $2W$ is
$$
N=\lfloor15W/4\rfloor+2.
$$
For $n\ge\lceil15W/4\rceil$, an exact minimax statement also holds. Among connected graphs on $n$ vertices, the least possible maximum number of vertices covered by at most $W$ closed neighbourhoods is
$$
\min(3W,\ 2W+\lceil n/5\rceil).
$$

## Coverage and Yu's upper examples

At round $2W$, Yu's burning-ball formulation gives $W$ balls of radius one and $W$ of radius zero. Centres may repeat and an already active source may be skipped. Consequently burning by that round is possible exactly when at most $W$ closed neighbourhoods leave at most $W$ vertices uncovered. Since the neighbourhoods of a spanning tree are contained in those of the graph, a universal tree bound suffices. [Yu, Proposition 2.1](https://arxiv.org/pdf/2612.24508v1#page=3)

Use Yu's path-of-roots construction, including the same truncated end for each residue. A full block has a root and two length-two arms. For $n=5m+t$ with $0<t<5$, add a root with, respectively, no arm, one length-one arm, one length-two arm, or both kinds of arm for $t=1,2,3,4$. Connect roots in a path. The noncore has $\lfloor4n/5\rfloor$ vertices. Each closed neighbourhood covers at most two of them. This bounds total coverage by $2W+\lceil n/5\rceil$ and obstructs burning at $2W$ whenever $\lfloor4n/5\rfloor>3W$. The first such $n$ is $N$, and this construction obstructs every larger order as well. A path supplies the other coverage upper bound, $3W$. For $W=4q+r$ with $r=0,1,2,3$, the corresponding values of $N-15q$ are $2,5,9,13$. [Yu, proof of Theorem 1.2(b)](https://arxiv.org/pdf/2612.24508v1#page=5)

## Constructive lower bound on coverage

Set $L=\max(0,n-4W,\lfloor4n/5\rfloor-3W)$. We show that at most $W$ centres leave at most $W+L$ misses. Orders one and two take one centre. For a larger tree choose any root. Repeatedly remove an inclusion-minimal full descendant subtree of order at least three in the current tree. Each child subtree then has order one or two, so a removed block is a rooted spider with short and two-edge arms. The surviving tree stays connected. If a one- or two-vertex remainder survives, attach it to the **last** block before any re-rooting. The cut edge meets that block at its root, and this adds one short or two-edge arm. Finally root any three-vertex path at its middle. Each block root now covers at least three vertices within its block. The argument uses only this within-block coverage. All edges between blocks can only help.

If there are at least $W$ blocks, use a root in each of any $W$. There are at most $n-3W\le W+L$ misses. Otherwise select all roots. Call a block pure if it has no short arms. It then has $b\ge2$ two-edge arms. Visit the pure blocks in increasing order of $b$. Replace the root of a visited block by all its middle vertices if the extra $b-1$ centres fit. If every replacement fits, the number of centres plus local misses is at most $n/2$. Indeed, a completed pure block contributes $b$ to this sum. A block with $\ell\ge1$ short arms contributes $1+b\le(1+2b+\ell)/2$. Add centres directly to missed vertices until the budget is used or there are no misses. There are then at most $\max(0,n/2-W)\le W+L$ misses.

It remains to consider the first unaffordable pure block, with $a\ge2$ arms. Keep its root and spend the $h$ remaining centres on distinct middle vertices there, where $0\le h\le a-2$. Write $M$ for total local misses. Charge a block with $k$ centres and $u$ local misses the amount $C=ak+(a-1)u$. For every block except the partial one, $(2a+1)C\le a^2 s$, where $s$ is the block order. The margins $a^2s-(2a+1)C$ are

| Block | Margin |
|---|---:|
| Completed pure block with $b\le a$ | $a(a-b)$ |
| Untouched pure block with $b\ge a$ | $(a+1)(b-a)$ |
| Block with $\ell\ge1$ short arms | $(a+1)b-a+a^2(\ell-1)$ |

The last margin is nonnegative. If $\ell=1$ then $b\ge1$, while if $\ell\ge2$ then $a^2\ge a$. The partial block has $k=1+h$, $u=a-h$, and $C=a^2+h$, with $s=2a+1$. All $W$ centres have now been used. Summing yields
$$
(a-1)(M-W)\le
\frac{a^2(n-4W)+W}{2a+1}+h.
$$
By definition of $L$, we have $n-4W\le L$ and $4n-15W\le5L+4$. Thus
$$
a^2(n-4W)+W
=(a^2-4)(n-4W)+4n-15W
\le(a^2+1)L+4
\le(2a+1)(a-1)L+4.
$$
The last difference of coefficients is $(a-2)(a+1)\ge0$. Since $4/(2a+1)+h<a-1$, integrality gives $M\le W+L$. Actual misses are at most the local count.

If $n<N$, then $n\le4W$ and $\lfloor4n/5\rfloor\le3W$, so $L=0$. This proves the converse to Yu's construction at the threshold. If $n\ge\lceil15W/4\rceil$, then $\lfloor4n/5\rfloor\ge3W$, and $n-W-L$ equals the displayed minimax coverage. The path and Yu's examples show exactness. At $n=4W$ this gives $2W+\lceil4W/5\rceil$ covered vertices in the least favourable graph. Yu's Question 5.1 on the global limsup remains open. [Yu, Question 5.1](https://arxiv.org/pdf/2612.24508v1#page=10)

## Checks and credited work

The exact tree dynamic program counts the best local coverage for each centre budget, distinguishing whether the parent and root of a subtree are selected. The checker compares it with brute centre subsets on small trees. It verifies the constructive algorithm and compares the stronger minimax formula with every tree in the relevant range of a census through order 13. The threshold residues and stronger-formula boundaries are also checked using paths and Yu's examples for $W=1,\ldots,24$. The proof above uses no exhaustive case enumeration. The Roman domination bound concerns a combined cost $2k+u$, while the converse here keeps separate budgets for centres and misses. Exact dynamic programming for tree coverage also appears in earlier work. [Chambers, Kinnersley, Prince and West](https://dwest.web.illinois.edu/pubs/romandom.pdf#page=3) · [Blair et al.](https://people.computing.clemson.edu/~goddard/papers/reinforcement.pdf)

Baris Ari directed this work through BarisLabs. OpenAI Codex with GPT-6.2 Sol developed the proof and code. Separate GPT-6.3 Astra agents reviewed the work and found the shorter converse and the stronger coverage statement developed here. There has been no independent human review or Lean formalisation.
