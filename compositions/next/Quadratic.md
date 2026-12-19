# A quadratic budget of twos

For a host with parts in $\{1,2\}$, write $g$ for a run length of ones
between twos or at an end. The rank sequence is unimodal if there are at
least

$$
20\sum_{g\ge3} g^2
$$

empty gaps. In particular this many appended twos suffice. Each long gap
can be grouped with $20g^2$ empty gaps, and all smaller gaps can be kept
separate. Within each group, append the empty gaps before the long gap.
The following bound makes each completed group log-concave, so the binary
induction of [GapProof.md](GapProof.md) applies to every prefix.

## Binomial smoothing bound

Let $h(x)=\sum_{j=0}^g h_jx^j$, with $g\ge2$ and $1\le h_j\le2$. Set
$s=20g^2$, $D=s+2$, and write $c_n=[x^n](1+x)^s h(x)$. Fix an interior rank
$n$ and give $J=j$ probability proportional to
$h_j\binom D{n+1-j}$. Set $B=n+1-J$ and $\mu=\mathbb E B$. The three coefficients
$c_{n-1},c_n,c_{n+1}$ are proportional, with the same factor, to

$$
\mathbb E[B(B-1)],\qquad \mathbb E[B(D-B)],\qquad
\mathbb E[(D-B)(D-B-1)].
$$

This follows by cancelling factorials in the three binomial coefficients
with upper index $D-2$. On writing $\sigma^2=\operatorname{Var}(B)$,
their log-concavity determinant is
$(D-1)(\mu(D-\mu)-D\sigma^2)$ after removing the common factor.
It suffices to show $\sigma^2\le\mu(D-\mu)/D$.

If both $n+1$ and $D+g-(n+1)$ are at least $g^2$, then both $B$ and $D-B$
are at least $g^2-g$. The required bound follows from

$$
\sigma^2\le g^2/4\le(g^2-g)/2\le\mu(D-\mu)/D.
$$

The first inequality uses $0\le J\le g$, and the last uses the fact that
one of $\mu,D-\mu$ is at least $D/2$.

Near the left end put $t=n+1\le g^2$. The weight at $j$, divided by the
weight at zero, is at most
$2\binom D{t-j}/\binom Dt\le2(t/(D-t+1))^j\le2/19^j$. Consequently

$$
\sigma^2\le\mathbb E[J^2]\le 2\sum_{j\ge1}j^2/19^j
=\frac{95}{729}<\frac12.
$$

Since $t\ge2$ at an interior rank and $\mathbb E J\le\mathbb E[J^2]$,
we have $\mu\ge1$. Also $D-\mu\ge D-t\ge19D/20$.
Thus $\mu(D-\mu)/D\ge19/20$. Reversing the polynomial proves the
same inequality near the right end. This completes the bound.

For $h=H_g=[g+1]+x$ the hypotheses hold. The group product is
$(1+x)^{20g^2}H_g$, and its shorter prefixes contain only empty-gap factors.
Since convolution preserves log-concavity, completed groups and all smaller
gap factors give the unimodal products needed by the binary induction.
The unrestricted binary case remains open here.

    python -B verify_quadratic.py

## A smaller sufficient bound

The budget can be reduced to $6\sum_{g\ge3} g^2$ empty gaps.
In the same proof set $s=6g^2$ and $D=s+2$. The central argument is
unchanged. For $2\le t\le g^2$ the ratio $t/(D-t+1)$ is at most
$1/5$. Hence

$$
\sigma^2\le\mathbb E J^2\le2\sum_{j\ge1}\frac{j^2}{5^j}
=2\frac{(1/5)(1+1/5)}{(1-1/5)^3}=\frac{15}{16}.
$$

Thus $\mu=t-\mathbb E J\ge2-15/16>1$ and
$D-\mu\ge D-t\ge1$. On $[1,D-1]$ the concave function
$u(D-u)/D$ is minimised at the ends. Since $D\ge26$,

$$
\frac{\mu(D-\mu)}D\ge\frac{D-1}{D}\ge\frac{25}{26}>\frac{15}{16}.
$$

Reversal covers the other end. This proves log-concavity of each group
with the smaller budget, and the same prefix induction applies.
