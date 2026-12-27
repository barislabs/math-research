# A finite-difference certificate

Let A_k(b,n) count the size-k antichains of [3] × [b] × [n].
Sort an antichain by its b-coordinate and then by its colour in [3].
Within a single row the colours are strictly increasing, since two
points of the same colour in one row would be comparable. Replace the
distinct n-coordinates by ordered ranks. A rank sequence is valid
exactly when every earlier point whose colour is at most the later
colour has strictly greater rank. With u distinct rows and v distinct
ranks, each such normalized sequence gives binom(b,u) binom(n,v)
antichains.

## Counting compressed antichains

The state stores u, v, the last colour, and three minima q_j. The
minimum q_j is the least rank of a point of colour at most j, or v+1
if that set is empty. A new point of colour c may start a fresh row.
It may stay in the current row when c is strictly greater than the
previous colour.

To insert a new rank r, lift all old ranks at least r by one. The
strict rank condition holds exactly when r ≤ q_c before the lift.
To reuse an old rank r, the condition is r < q_c. There is no lift.
In either case update each lifted minimum with min(r,q_j) for j ≥ c.
Deleting the last point of a normalized sequence gives a unique parent
and uniquely identifies a reused or newly inserted rank. This proves
the dynamic recurrence, including multiplicities.

For x=1/b and y=1/n, put f_k(x,y)=A_k(b,n)/(bn)^k. Since u,v ≤ k, the
two factors binom(b,u)/b^k and binom(n,v)/n^k are polynomials in x and y.
The first is x^(k-u) times the product of (1-i x) for i=0,…,u-1, divided
by u!. The other has the same formula in y. Thus the recurrence gives
f_0 through f_14 exactly as rational polynomials. The checker compares
the coefficients against eight independently enumerated small boxes
and verifies symmetry under exchange of the last two coordinates.

## A sign test on the integer quadrant

Use the unscaled polynomial with coefficients A_k(b,n). If all its
roots are real, they are strictly negative, since the constant term
is 1 and all coefficients are nonnegative. If a runs through the
positive reciprocals of the absolute root values, with multiplicity,
write s_j=sum a^j. Newton's identities compute s_1 through s_14
from A_1 through A_14.

The order-seven matrix with entries s_(i+j+2), 0≤i,j≤6, is positive
semidefinite in the real-rooted case. Its quadratic form is the sum
of a² times the square of sum_i v_i a^i. Its determinant must then
be nonnegative.

Each A_k is a rational polynomial of degree at most k in each of
b,n, since its distinct-coordinate types contribute multiples of
binom(b,u) binom(n,v) with u,v≤k. For k>0, each such term is divisible
by bn in the rational polynomial ring. Newton's identities preserve
these divisibility and degree bounds for s_k. They also give a
denominator dividing (k!)² for every coefficient of s_k. For a
product of A_j with indices adding to k, the product of the j!
divides k! by the multinomial formula. The power-sum recurrence is
an integer linear combination of such products.

Set K=(14!)² and form the determinant P(b,n) of the matrix with
entries K s_(i+j+2)/(bn). The entries are integer polynomials and
P has the same sign as the original determinant for positive b,n.
In each determinant product the indices add to 56. The division
by bn in each of seven entries lowers the degree bound to 49 in
each variable.

Evaluate P exactly by Bareiss elimination on the grid b,n=4,…,53.
A rational polynomial of degree at most 49 in each variable equals
its bivariate Newton forward-difference expansion at (4,4). The
coefficient of binom(b−4,i) binom(n−4,j) is the mixed forward
difference of orders i,j at that point. The checker verifies that
the constant is negative and all the other coefficients are
nonpositive. The basis terms are nonnegative for integers b,n≥4.
Therefore P is strictly negative throughout that integer quadrant,
contradicting real-rootedness.
