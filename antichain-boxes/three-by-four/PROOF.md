# The 3 × 4 antichain polynomial at every positive integer height

For the poset [3] × [4] × [n], let P_n(x) count antichains by size.
Every antichain chooses at most one height in each base fibre. If two
selected base sites are comparable, the assigned heights must strictly
decrease along that comparison. Let a(k,j) count the compressed maps
on k selected sites with exactly j occupied levels. An ordered
partition into levels is obtained by removing a nonempty set of the
current minimal sites at each level, in decreasing height order.
Choosing the j actual heights gives

    c_k(t) = sum_j a(k,j) binom(t,j)

as a polynomial extension of the k-th coefficient to real t. It has
degree at most k, and c_0 is 1. The checker regenerates the level
counts by this recurrence and independently calibrates small n by
direct compatible height assignments.

## Uniform exact certificate

Form the monic reciprocal Q_t(y)=y^12 P_t(1/y). Newton's identities
give power sums s_j(t) polynomial in t of degree at most j. This
follows inductively because each Newton term has the form c_i s_(j-i)
or j c_j. The Hermite matrix H(t) has entry s_(i+j)(t) for i,j=0,...,11.
Each determinant term uses all these row and column indices once, so
D(t)=det H(t) has degree at most 132.

The checker evaluates -D at t=7,8,...,139 by integer Bareiss
elimination with exact-divisibility assertions and constructs the
Newton interpolation polynomial. These 133 evaluations determine the
polynomial of degree at most 132. It expands each Newton term in
ordinary powers of x=t-7, with common denominator 132 factorial. All 133
numerators are strictly positive, including the constant. It checks
the expansion back at every interpolation input, and checks fresh
evaluations by independent rational Gaussian elimination at
t=7,13,37,139,141,400. Consequently D(t)<0 throughout the real ray
t>=7. No intervening real interval or integer gap remains.

The Hermite matrix is the product of the Vandermonde matrix of the roots and its transpose, with one column per root counted with multiplicity. Repeated roots would give repeated columns and zero determinant. The associated trace form factors through evaluations on the roots.
When the roots are distinct each real evaluation contributes one
positive square. The real and imaginary parts of each conjugate
pair contribute one positive and one negative square. A nonsingular
Hermite matrix therefore detects distinct roots, and its positive
index minus its negative index counts the real roots. The eigenvalues
of this real symmetric matrix depend continuously on the entries.
Its determinant is nonzero on the connected ray, so its inertia is
constant there.

At t=7 exact rational congruence elimination gives (9,3,0) in positive,
negative and zero order. A separate primitive rational Sturm chain
gives six negative roots and three conjugate pairs. For integer
n>=7 the original polynomial has positive constant and nonnegative
coefficients. It has degree 12 because all 12 fibres can be selected
by decreasing heights along the rank levels. Reciprocating preserves
the real/nonreal split and multiplicities. Thus at each such n the
original polynomial has six simple negative roots and three simple
nonreal conjugate pairs.

## Small heights

The exact Sturm chains and Hermite signatures in `check.py` give the following classification. All roots
listed are simple.

| n | Degree | Negative roots | Nonreal conjugate pairs |
|---:|---:|---:|---:|
| 1 | 3 | 3 | 0 |
| 2 | 6 | 6 | 0 |
| 3 | 8 | 6 | 1 |
| 4 | 10 | 4 | 3 |
| 5 | 11 | 5 | 3 |
| 6 | 12 | 8 | 2 |
| n >= 7 | 12 | 6 | 3 |

Hermite's root-counting theorem is used through the evaluation-form
argument above. Bareiss elimination supplies the integer determinant,
and Newton interpolation uses the degree bound proved above. This
proof concerns [3] × [4] heights. For context on the short-side and
3 × 3 cases, see [the 3 × 3 proof](../NOTE.md). [Chen–Dong–Tang](https://arxiv.org/pdf/2609.28983) · [Jiang](https://arxiv.org/pdf/2609.10609)

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and GPT-6.3 Astra developed and checked the argument. Review to date is by agents. Lean formalisation and human peer review are outstanding. We make no priority claim.
