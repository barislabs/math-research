# The 4 × b × n antichain polynomial

For integers b,n≥4, this polynomial has nonreal zeros.

## Counting types

Let [r] = {1,…,r} with its usual order, and give the box the
coordinatewise order. A point has a colour in [4], a row in [b] and
a rank in [n]. Order a size-k antichain by increasing row, and within a row by
strictly increasing colour. Two points of the same colour and row
would be comparable. Compress the distinct rows and ranks in order.
If the next colour is c, all previous points of colours at most c
must have strictly larger rank. This is sufficient too, since in a
shared row all previous colours are smaller. Use four minima q_c to
record the least rank within those colour sets, using v+1 for an empty
set when v ranks have appeared. For an inserted rank r, require
r≤q_c and lift ranks at least r. For a reused rank, require r<q_c.
For a point in the same row also require its colour to exceed the
previous colour. Each resulting type with u rows and v ranks
contributes binom(b,u)binom(n,v). Deleting the last point recovers
its unique parent and rank-insertion choice.

## Sign certificate

Newton's identities compute the power sums s_j of the negatives
of the reciprocal roots, counted with multiplicity.
For a real-rooted polynomial with constant term 1 and nonnegative
coefficients, the order-seven matrix [s_(i+j+2)] must be positive
semidefinite for indices 0 to 6. Indeed, each negative reciprocal
root x contributes the outer product of (x, x², …, x⁷) with itself.
Newton's identities express each s_k as a sum of products of
coefficients whose indices sum to k. Every positive-index coefficient
has a factor bn since a nonempty antichain uses both a row and a rank.
Each entry therefore has degree at most i+j+2 separately in b
and n and a factor bn in the rational polynomial ring. Multiplying
by (14!)² clears denominators, since the product of factorials of
any list of positive indices summing to k divides k!. Across each
determinant product the indices sum to 56. Dividing each entry by
bn gives a determinant of degree at most 49 separately in b and n
without changing its sign in the positive quadrant.

In `check.py`, evaluate that integer determinant on the
50×50 grid from 4 through 53. Interchanging the last two axes preserves
the order, so the checker can reflect half the grid. Exact mixed forward differences
give its bivariate Newton coefficients at (4,4). The constant is
strictly negative and every other coefficient is nonpositive.
Each basis term binom(b-4,i) binom(n-4,j) is nonnegative for
integers b,n≥4. The determinant is therefore strictly negative
throughout the claimed quadrant.
