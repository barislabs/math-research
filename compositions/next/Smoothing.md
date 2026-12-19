# Appending twos eventually gives unimodality

For every host with parts in $\{1,2\}$, appending sufficiently many twos
makes its rank polynomial unimodal. More precisely, for each run of ones
of length $g\ge3$, budget

$$
b_g=g(g-1)\left(\binom{g}{\lfloor g/2\rfloor}-1\right)
$$

empty gaps. If a binary host already has at least $\sum_g b_g$ empty gaps,
its rank polynomial is unimodal. Empty gaps are the runs of length zero
between consecutive twos and at the two ends of the host.

## Binomial smoothing

Let $h(x)=\sum_{j=0}^g h_j x^j$ with every $h_j>0$, set
$v_j=h_j/\binom gj$, and write $v_-=\min v_j$, $v_+=\max v_j$.
For $D=s+g\ge2$ the coefficients of $(1+x)^s h(x)$ are

$$
c_n=\binom Dn u_n,\qquad
u_n=\mathbb E\,v_{J_n},
$$

where $J_n$ counts distinguished items among the first $n$ draws from
a uniformly random permutation of $D$ items, $g$ of them distinguished.
The formula follows by counting the number of draws of each type.

Let $Y,Z$ indicate whether the next two items are distinguished.
Exchangeability gives

$$
u_{n+2}-2u_{n+1}+u_n
=\mathbb E\bigl[v_{J_n+Y+Z}-v_{J_n+Y}-v_{J_n+Z}+v_{J_n}\bigr].
$$

The expression inside vanishes unless $Y=Z=1$, and in that event is
at most $2(v_+-v_-)$. Hence the second difference of $\log u_n$ is at
most $2g(g-1)(v_+/v_--1)/(D(D-1))$, by the tangent bound
$\log t-\log u_{n+1}\le(t-u_{n+1})/u_{n+1}$ and $u_{n+1}\ge v_-$.

The second difference of $\log\binom Dn$ is at most
$-1/(n+2)-1/(D-n)\le-4/(D+2)$. In particular the product coefficients
are log-concave as soon as

$$
D-1\ge g(g-1)(v_+/v_--1).
$$

For the factor $H_g=[g+1]+x$ with $g\ge3$, one has $v_+=1$ and
$v_-=1/\binom{g}{\lfloor g/2\rfloor}$. Thus $H_g(1+x)^{b_g}$ is
log-concave.

## Apply the binary gap induction

Use the binary induction of [GapProof.md](GapProof.md). Reorder the
gaps using the commutative gap product. For each long gap, first
insert its allotted empty gaps, then the gap itself. The product of
the completed blocks is log-concave, since the current block ends
with the log-concave factor $H_g(1+x)^{b_g}$. Throughout each block
the prior product and all partial prefixes have log-concave factors.
The remaining short-gap factors are log-concave as well. Hence the
path of prefixes has unimodal gap products and the rank induction
applies. Appending a two adds one empty gap, so any fixed binary
host eventually meets the budget.

This argument does not require the mixed-gap log-concavity certificate.
The explicit sufficient bound is not asserted to be minimal.

    python -B verify_smoothing.py
