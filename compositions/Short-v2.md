# Rank counts of composition ideals

Let $F_w(x)=\sum_{u\preceq w}x^{|u|}$, where $u\preceq w$ means that the
parts of $u$ fit in strictly increasing positions of $w$, and $|u|$ is
their sum. The empty composition contributes 1. We prove Vatter's conjecture
when a largest part is at least the sum of all the others minus five, and give
extremal and equality results for rank counts. The unrestricted conjecture
remains open here. [Vatter, Conjecture 2.6](https://dmtcs.episciences.org/en/articles/17543/download)

## The largest-part identity

Write $w=L,M,R$, where $M$ is a largest part, $A=F_L$, $B=F_R$, and
$S_t=x+\cdots+x^t$. Greedy matching from the left partitions the words into
those wholly in $L$ and those that use $M$ for the first letter that fails
to fit in $L$. The latter split uniquely at that letter. Greedy matching
from the right gives $F_{L,M}=1+S_M A$. Consequently

$$
F_w=A+B+(S_M-1)AB. \tag{1}
$$

Zhang and Zhang use this identity in their proof for monotone arms. The greedy
argument applies to arbitrary arms. [Zhang–Zhang, §4](https://arxiv.org/abs/2611.28619)

## Unimodality with a large part

Put $a=|L|$, $b=|R|$, and $W=a+b$. For a polynomial $D$ of degree $d$ write
$D^*=x^dD(1/x)$. Equation (1) gives

$$
F_w^*=(1+x+\cdots+x^{M-1})(AB)^*
      -x^M(A^*-x^a)(B^*-x^b)+x^{M+W}.
$$

Its coefficients increase weakly through $M-1$, and through $M$ when $W>M$.
At that additional edge the gain is $[x^M](AB)^*-1$, with one more unit subtracted
when both arms are nonempty. Every rank of an arm is nonempty, and an interior
rank of a product of two nonempty arms has at least two splits. Thus the original
ranks decrease weakly from $W+1$, or from $W$ when $W>M$.

For the Pouzet–Rosenberg midpoint comparison, divide $N=M+W$ labelled points
into ordered blocks of sizes $w$. The type of a subset lists its nonzero block
occupancies. The operator $U_i$ sends a real function on $i$-subsets to its subset
sum on each $(i+1)$-subset. It preserves functions of type, since a block of
occupancy $j$ offers exactly $j$ deletions. Counting entries gives
$U_i^{\mathsf{T}}U_i-U_{i-1}U_{i-1}^{\mathsf{T}}=(N-2i)I$, with $U_{-1}=0$. Thus $U_i$ is injective
for $i<N/2$. The dimensions of the type spaces give weak increase through
$\lceil N/2\rceil$. Together the ranges leave at most one uncontrolled edge if
$W\le M+3$, which suffices. [Pouzet–Rosenberg, Corollary 2.11](https://doi.org/10.1016/S0195-6698(86)80007-5)

For $W=M+4$ or $M+5$, the two remaining edges end at $W-1$ and $W$.
The cases $M\le2$ lie within the exact direct check through weight 10 below.
By (1) we may interchange the arms and take $a\le b$. Define $p_i=[x^i]AB$,
$q_i=p_{W-i}$, and $\Delta_i D=[x^i](1-x)D$. Then

$$
\begin{aligned}
\Delta_{W-1}F_w&=2q_2-q_1-p_{W-M-2}+\Delta_{W-1}(A+B),\\
\Delta_WF_w&=2q_1-1-p_{W-M-1}+\Delta_W(A+B).
\end{aligned}
$$

An arm of weight $c$ has at least two words at every rank from 2 to $c-1$,
unless it is all ones or has just one part, in which cases its profile is an
interval. Up to the length of the arm use the all-one word and a word with a 2.
Above that length use two ways of distributing the excess over one per part,
or omit a unit part in the case of only one larger capacity. If $r=[x]A^*$,
then $[x^2]A^*\ge r-1$ for $a\ge2$. Indeed $r$ counts the non-unit parts and
the runs of ones. Delete a unit, or lower a part if there are no units, and
the count drops by at most one. These statements also hold for $B$, with
$s=[x]B^*$. A nonempty arm has $r=1$ exactly when its profile is an interval.
Let $t$ count the noninterval arms.

**Case $W=M+4$.** With both arm weights at least two, $p_2=3+t$,
$q_2\ge rs+2$, and the correction at
$W-1$ is at least $-1$. Hence the first edge is at least
$2rs-r-s-t\ge0$. With a smaller arm of weight one the edge is
$2[x^2]B^*-B_2-1$, and with an empty arm it is $[x^2]B^*-B_2$, where
$B_j=[x^j]B$. Both are nonnegative by the rank bounds.

**Case $W=M+5$.** If both arm weights are at least three, corrections vanish.
If $r+s=2+t$, then $p_4\ge 2^t+3\ge2(r+s)-1$, using the rank-two terms,
the rank-three terms, and a rank-four term from an arm of weight at least four.
The second edge is nonpositive. Otherwise either one arm is an interval and
the other has at least three deficit-one words, or $r,s\ge2$ with one at least 3.
In the first case label the interval arm by $A$, so $s\ge3$, and
$2q_2-q_1\ge3s-1\ge8\ge p_3$. In the second it is at least
$2rs+r+s-4\ge13>p_3$. Here $p_3=A_3+B_3+A_2+B_2$ with
$A_2,B_2\le2$, $A_3,B_3\le4$, and both rank counts of an interval arm equal to 1.
The first edge is nonnegative.

For a smaller arm of weight two the first edge is
$2[x^2]B^*+s-B_3-B_2-1$. It is nonnegative for $s=1$ or $s\ge3$. For
$s=2$, $p_4=B_4+B_3+B_2\ge5=2(r+s)-1$, so the second edge is nonpositive.
For a smaller arm of weight one the edges are $2[x^2]B^*-B_3-B_2$ and
$2s-B_4-B_3$. If the first is negative, the rank bounds give $s\le3$
and $B_3\ge3$. Since $b\ge7$, $B_4\ge B_3$, and the second edge is
nonpositive. With an empty arm the edges are $[x^2]B^*-B_3$ and $s-B_4$.
If the latter is positive, $[x^2]B^*\ge s-1\ge B_4\ge B_3$. In every case
at least one of the two edges has the required sign. This proves unimodality.

## Extremal rank counts and equality

Fix $M\ge2$, its multiplicity $r\ge1$, and the total remaining weight $W$.
Among all such hosts, $1^W M^r$ minimises every rank count. Equality holds
precisely when all smaller parts lie in one gap between maximum parts or at an
end, and that gap is empty, all ones, or a singleton.

Indeed, put $K=S_M-1$ and split $w$ at its maximum parts. If the gap
polynomials are $A_i$, (1) makes $1+KF_w=\prod_i(1+KA_i)$. Each factor equals
$F_{\mathrm{gap},M}-F_{\mathrm{gap}}$ and is nonzero and coefficientwise
nonnegative. Replacing a gap by an all-one gap of the same weight lowers its
rank polynomial to an interval. It lowers $F_w$ coefficientwise and changes
it unless that gap already has an interval profile.

More generally, if all smaller parts equal $a<M$, put $y=S_a$ and
$G_g=1+K(1+y+\cdots+y^g)$ for a gap of length $g$. Moving a smaller part from
gap $g$ to gap $h$ when $g\ge h+2$ changes $F_w$ by the product of the
other gap factors times

$$
\frac{G_{g-1}G_{h+1}-G_gG_h}{K}
   =(S_M-S_a)(y^{h+1}+\cdots+y^{g-1}).
$$

This is nonzero and coefficientwise nonnegative. Hence balanced gaps maximise
every rank and putting all smaller parts in one gap minimises every rank within
each two-valued family. Applying the latter result to the all-one replacements
proves the unrestricted minimum and its equality statement above.

**Rank-equivalence for two part sizes.** For fixed $a<M$, consider hosts with parts
in $\{a,M\}$. If the number $r$ of copies of $M$ is fixed, rank-equivalence is
exactly equality of the gap-length multisets. The product identity gives one
direction. For the other,
write $G_g=U+Vy^{g+1}$ with $U=(S_M-y)/(1-y)$ and $V=(1-S_M)/(1-y)$. Equal rank
polynomials have equal degree $a\sum g+rM$, so the prefactors
$V^{r+1}y^{\sum g+r+1}$ cancel in their products. Each remaining factor
$1+(U/V)y^{-g-1}$ is a power series in $x^{-1}$ beginning
$1-x^{-a(g+1)}$, since $U/V$ tends to $-1$ at infinity. Cancel common gap factors.
At the smallest remaining gap size, the first nonconstant coefficient counts
its multiplicity with a minus sign. A difference of multisets would therefore
give unequal products.

If $a\ge2$, the polynomial itself fixes $r$ for nonempty hosts. Its deficit-one
count is the number $m$ of parts, since lowering any part gives a distinct word. Thus
$r=(\deg F_w-am)/(M-a)$. If $a=1$, replace every gap of length $M$ by two empty
gaps before comparing the multisets. This preserves the product because
$G_M=G_0^2=S_M^2$. Conversely, if two products agree and the first has $d$ fewer
factors, multiply the first by $G_0^{2d}$ and the second by $G_M^d$. Their factor
counts now agree, so the fixed-$r$ result identifies the enlarged multisets.
Apply the gap replacement and cancel the added empty gaps. This gives exactly
the stated equivalence for arbitrary multiplicities.

## Checks and prior work

Run these commands from this directory.

    python -I search_compositions.py --check
    python -B verify_short.py

The first compares two counting recurrences with direct deduplication on 1,024
hosts, including the base cases. The second checks 53,828 boundary cases, 65,519
minimum and equality cases, and 7,049 two-valued extremality and rank-equivalence
cases by the independent greedy recurrence.

Zhang–Zhang's Theorem 1.1 treats at most one descent and bitonic hosts. They report
an earlier near-dominant-peak result of Zhanhe Zhang in the one-descent setting,
and Chen's results for at most six parts and some bitonic hosts. The review covered the
summary. Chen’s full text was unavailable for comparison. Priority of the extensions remains
unconfirmed. [Zhang–Zhang §§1 and 5](https://arxiv.org/abs/2611.28619), [Z. Zhang](https://ssrn.com/abstract=7397439), [Chen](https://ssrn.com/abstract=7385218)

OpenAlex also indexes a seven-part result by Xuanming Zhang. The associated
Zenodo record returned HTTP 410, so its scope remains an unverified lead.
The upstream lean4human entry stages the unrestricted conjecture.
[OpenAlex W7240218110](https://openalex.org/W7240218110),
[lean4human preparation PR](https://github.com/lean4human/L4H-20261212-034143-8B3F-CompositionPrincipalDownsetsAreRankUnimodalInSubwordOrder/pull/1)
