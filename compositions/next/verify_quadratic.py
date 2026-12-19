"""Check the exact moment identities and quadratic smoothing in Quadratic.md."""

from random import Random

from verify_gap_proof import convolve
from verify_smoothing import binomial_row, log_concave


def moment_check(coefficients, s):
    D = s+2
    g = len(coefficients)-1
    common = D*(D-1)
    row = binomial_row(D)
    p = convolve(coefficients, binomial_row(s))
    for n in range(1, s+g):
        weighted = [(B, h*row[B]) for j, h in enumerate(coefficients)
                    if 0 <= (B := n+1-j) <= D]
        total = sum(weight for B, weight in weighted)
        first = sum(B*weight for B, weight in weighted)
        second = sum(B*B*weight for B, weight in weighted)
        left, middle, right = p[n-1:n+2]
        assert common*left == second-first
        assert common*middle == D*first-second
        assert common*right == D*(D-1)*total-(2*D-1)*first+second
        variance = second*total-first*first
        assert common**2*(middle*middle-left*right) == (D-1)*(first*(D*total-first)-D*variance)
    return s+g-1


def verify():
    random = Random(230824)
    moments = 0
    for _ in range(60):
        g = random.randrange(2, 8)
        coefficients = [random.randrange(2, 5) for _ in range(g+1)]
        moments += moment_check(coefficients, random.randrange(0, 9))

    for g in range(3, 13):
        coefficients = [1, 2]+[1]*(g-1)
        assert log_concave(convolve(coefficients, binomial_row(20*g*g))), g
    for _ in range(40):
        g = random.randrange(2, 10)
        coefficients = [random.randrange(2, 5) for _ in range(g+1)]
        # Scaling by 2 corresponds to coefficients in {1, 3/2, 2}.
        assert log_concave(convolve(coefficients, binomial_row(20*g*g))), coefficients
    return moments


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    print(f'{verify()} exact moment-identity checks and 50 quadratic smoothing checks')
