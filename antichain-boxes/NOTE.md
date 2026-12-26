# Real-rootedness for the 3 × 3 × n antichain polynomial

Let $P_n(x)=\sum_A x^{|A|}$, where $A$ ranges over the antichains of $[3]\times[3]\times[n]$ in the coordinatewise order. For integer $n\ge6$, $P_n$ has nine simple negative roots. At $n=3,4,5$ its respective degrees are $7,8,9$. All roots are simple in these three cases, with exactly one nonreal conjugate pair and all other roots negative.

## Coefficients and independent formula

A base fibre is a chain, so an antichain projects injectively to a set $S$ of the nine base sites. Its heights strictly decrease along every pair of distinct comparable sites in $S$. Compress the list of occupied heights into $r$ nonempty levels, ordered from highest to lowest. The next level is any nonempty subset of the minimal sites still present. This gives a bijective recurrence. Selected sites have no strict predecessors left, and selecting such a subset never violates a comparison with any later level. Each compressed map can be lifted by choosing its $r$ actual heights, in a prescribed decreasing order. Hence the coefficient of $x^k$ is $\sum_r A_{k,r}\binom nr$, where $A_{k,r}$ is the number of compressed maps across all base subsets of size $k$.

An independent check uses the formula recorded by Witek in OEIS A338217, attributed there to Witek, Langner, Moś and Chou, equation (13). With out-of-range lower indices interpreted as zero, it is

$$
\begin{aligned}
[x^k]P_n(x)={}&\binom9k\binom nk
 +\left(10\binom7{k-2}-\binom6{k-2}\right)\binom{n+1}k\\
&+\left(20\binom5{k-4}+\binom3{k-3}-\binom3{k-5}\right)\binom{n+2}k\\
&+\left(10\binom3{k-6}+\binom2{k-5}+\binom3{k-5}\right)\binom{n+3}k
 +\binom2{k-7}\binom{n+4}k.
\end{aligned}
$$

If $w_i(k)$ is the weight of $\binom{n+i}{k}$ in this formula, Vandermonde gives its coefficient in the binomial basis as $\sum_{i=0}^4 w_i(k)\binom{i}{k-r}$. The checker compares all 100 entries to the compressed-height recurrence. Direct comparability-graph deletion also checks every coefficient through $n=5$, and evaluation at $x=1$ agrees with the MacMahon box product through $n=100$. [OEIS A338217](https://oeis.org/A338217) · [Witek, Langner, Moś and Chou, equation (13)](https://match.pmf.kg.ac.rs/electronic_versions/Match78/n2/match78n2_487-504.pdf#page=6)

## Uniform root certificate

Use $x_j=-(a_j n+b_j)/(c_j n^2)$ for the ten triples in order

    (0,0,1), (2,0,5), (1,0,1), (2,0,1), (20,21,7),
    (9,0,2), (67,300,10), (8,30,1), (11,60,1), (100,0,1).

The adjacent cross-product differences after clearing the common $n^2$ factor are $2n$, $3n$, $n$, $6n+21$, $23n-42$, $44n+600$, $13n$, $3n+30$, and $89n-60$. They are all positive for $n\ge6$, giving $0=x_0>x_1>\cdots>x_9$.

For each $j$ write $F_j(n)=(-1)^j(c_j n^2)^9P_n(x_j)$. The coefficient of $x^k$ has degree at most $k$ in $n$, so $F_j$ has degree at most $k+k+2(9-k)=18$. Using the independently shifted formula at $n=6,\ldots,24$, the checker finds $\Delta^r F_j(6)>0$ for every $r=0,\ldots,18$. These are integer calculations. Newton's formula gives $F_j(6+m)=\sum_{r=0}^{18}\binom mr\Delta^r F_j(6)>0$ at every integer $m\ge0$. In each negative interval $(x_{j+1},x_j)$ there is a root by the sign change. The polynomial has degree at most nine by projection, so there is exactly one root in each interval and all are simple.

At $n=3,4,5$ exact rational Sturm counts give respectively $5,6,7$ negative roots, no positive roots and a constant gcd with $P_n'$. An independent check uses the Hermite matrix $(s_{i+j})_{i,j=0}^{d-1}$ of the power sums $s_r$ of the roots, computed by Newton identities from the shifted formula. Rational congruence elimination gives inertias $(6,1,0),(7,1,0),(8,1,0)$, in positive, negative, zero order. For these nonsingular matrices the roots are distinct, since the matrix factors through evaluation at the roots. In real coordinates each real evaluation contributes a positive square and each conjugate pair contributes one positive and one negative square. This gives the same three exact counts. The checker includes the adjacent boundary $n=6$.

## Context and credit

Ding and Dong already give the $n=3$ and $n=5$ examples and record the failure of real-rootedness at $n=3$. Chen, Dong and Tang's Theorem 3.4 excludes palindromicity for these boxes, and Theorem 3.18 treats shortest side at most two. Their Theorem 1.2 assumes palindromicity. Jiang's Theorem 1.2 treats a two-element factor. The claim here is the uniform classification and multiplicities for the stated family. [Ding–Dong, Examples 3.6 and Remark 4.4](https://arxiv.org/pdf/1905.06692#page=7) · [Chen–Dong–Tang](https://arxiv.org/pdf/2609.28983) · [Jiang](https://arxiv.org/pdf/2609.10609#page=2)

Baris Ari directed this work through BarisLabs. OpenAI Codex with GPT-6.2 Sol developed the proof and code. A separate GPT-6.3 Astra agent reviewed the work and suggested the independent formula and forward-difference check. There has been no independent human review or Lean formalisation.
