# Unimodality for three long gap factors

**Claim.** For any three lengths at least 3, the product of their binary gap
factors is unimodal. No bound on their spread is needed.

Use the notation of [GapProof.md](GapProof.md) and write the lengths as
$A-1,B-1,C-1$, where $4\le A\le B\le C$. Write $d_n$ for the
first difference of this triple product, padding coefficients with zeros.
Before the first pair shift, i.e. for $n<A+B$, the expansion in the
gap proof gives

$$
d_n=D_3(n)-D_2(n-A)-D_2(n-B)-D_2(n-C).
$$

For $n<A$ this is positive. For $A\le n<B$ it is at least
$n+3-(n-A+4)=A-1>0$, by the gap proof's coefficient formulas.

Write $\delta D(t)=D(t)-D(t-1)$. For nonnegative $t$ the values of
$\delta D_2(t)$ are $1,3,2,0,1,1,\ldots$. The values of
$\delta D_3(n)$ from $n=4$ are $-1,2,1,1,\ldots$.
Hence on $B\le n<A+B$ the sequence $d_n$ is nonincreasing apart
from at most one upward step of size at most one. Indeed, at $n=5$
both $n-A$ and $n-B$ belong to $\{0,1\}$ if this index is in
range. From $n=6$ both corresponding subtractions can vanish together
only at $n=A+3=B+3$. The third subtraction never increases the step.
Since the values are integers, a negative value cannot be followed by a
positive one anywhere in this range.

Finally, the difference polynomial is

$$
(R-x^C)H_{A-1}H_{B-1}.
$$

Its first term has degree $A+B$ and leading coefficient $-1$.
Its subtracted term is coefficientwise nonnegative. Thus $d_n\le0$ for
all $n\ge A+B$, completing the proof.

The binary induction in the gap proof consequently permits **four** arbitrary
ungrouped long gaps. Before the final append at most three such factors
are present. Completed blocks and small factors still have log-concave
product.

The test in [triples.py](triples.py) checks all 41,664 sorted triples of
lengths from 3 to 64 by direct multiplication, including the sign and
one-step estimates above. This is supplementary evidence.
