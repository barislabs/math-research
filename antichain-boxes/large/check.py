#!/usr/bin/env python3
"""Exact degree-14 certificate for nonreal zeros in large three-dimensional boxes."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json
from math import comb, factorial

DEGREE = 14
ORDER = 7
SHIFT = 2
# Andrew Elvey Price's A007767 table, cross-checked before packaging.
INTERVAL_COUNTS = (
    1, 1, 3, 17, 151, 1899, 31711, 672697, 17551323, 549500451,
    20246665349, 864261579999, 42190730051687, 2329965898878307,
    144220683681814515,
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def rank_counts(maximum):
    # The first axis is sorted and distinct, the third axis always distinct.
    distinct, tied = {(): 1}, {}
    yield 1, 0
    for m in range(maximum):
        n_distinct = n_tied = 0
        new_distinct, new_tied = defaultdict(int), defaultdict(int)
        last = m + 1 == maximum
        for q, multiplicity in distinct.items():
            n_distinct += multiplicity * (m + 1 + sum(q))
            n_tied += multiplicity * sum(q)
            if last:
                continue
            for rank in range(1, m + 2):
                lifted = tuple(x + (x >= rank) for x in q)
                limited = tuple(min(rank, x) for x in q)
                new_distinct[(rank,) + limited] += multiplicity
                for c, minimum in enumerate(q):
                    if minimum < rank:
                        break
                    new_distinct[lifted[:c+1] + (rank,) + limited[c+1:]] += multiplicity
                    new_tied[lifted[:c] + limited[c:]] += multiplicity
        for q, multiplicity in tied.items():
            n_tied += multiplicity * (m + 1 + sum(q))
            if last:
                continue
            for rank in range(1, m + 2):
                lifted = tuple(x + (x >= rank) for x in q)
                limited = tuple(min(rank, x) for x in q)
                new_tied[(rank,) + limited] += multiplicity
                for c, minimum in enumerate(q):
                    if minimum < rank:
                        break
                    new_tied[lifted[:c+1] + (rank,) + limited[c+1:]] += multiplicity
        if not last:
            require(n_distinct == sum(new_distinct.values()), f'distinct transition at {m}')
            require(n_tied == sum(new_tied.values()), f'tied transition at {m}')
        yield n_distinct, n_tied
        distinct, tied = new_distinct, new_tied


def powers(coefficients):
    sums = [Q(0)]
    for k in range(1, len(coefficients)):
        first = (-1)**(k-1) * k * coefficients[k]
        sums.append(first + sum((-1)**(j-1)*coefficients[j]*sums[k-j] for j in range(1,k)))
    return sums


def witness(moments):
    matrix = [[moments[SHIFT+i+j] for j in range(ORDER)] for i in range(ORDER)]
    rows = [row.copy() for row in matrix[:-1]]
    for i, row in enumerate(rows):
        pivot = row[i]
        require(pivot > 0, f'nonpositive elimination pivot at {i}')
        rows[i] = [value / pivot for value in row]
        for j in range(i+1, len(rows)):
            factor = rows[j][i]
            rows[j] = [a - factor*b for a,b in zip(rows[j], rows[i])]
    vector = [Q(0)] * (ORDER-1) + [Q(1)]
    for i in reversed(range(ORDER-1)):
        vector[i] = -sum(rows[i][j]*vector[j] for j in range(i+1,ORDER))
    require(all(sum(a*b for a,b in zip(row,vector)) == 0 for row in matrix[:-1]),
            'witness does not annul the first six Hankel rows')
    value = sum(vector[i]*matrix[i][j]*vector[j] for i,j in product(range(ORDER),repeat=2))
    require(value < 0, 'witness is not negative')
    return vector, value


def multiply(a, b):
    result = [Q(0)] * (DEGREE+1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:DEGREE+1-i]):
                if y:
                    result[i+j] += x*y
    return result


def envelope(distinct, tied):
    leading = [Q(m, factorial(k)**3) for k,m in enumerate(distinct)]
    one_tie = [Q(0)] + [Q(t,factorial(k-1)*factorial(k)**2) for k,t in enumerate(tied[1:],1)]
    vector, value = witness(powers(leading))
    weights = multiply(vector, vector)
    pairs = [comb(k,2) for k in range(DEGREE+1)]
    linear_deficit = [p*a-b for p,a,b in zip(pairs,leading,one_tie)]
    require(all(d >= 0 for d in linear_deficit), 'negative leading deficit')
    # -error_below*S² <= (L - e) - linear_deficit*S <= error_above*S².
    error_above = [p*t for p,t in zip(pairs,one_tie)]
    error_below = [Q(p*p,2)*c + (Q(p*p,2)-Q(p,6))*c
                   for k,(p,c) in enumerate(zip(pairs,leading))]
    error_absolute = [max(a,b) for a,b in zip(error_above,error_below)]
    reciprocal = [Q(1)]
    for k in range(1,DEGREE+1):
        reciprocal.append(-sum(leading[j]*reciprocal[k-j] for j in range(1,k+1)))
    unit = [Q(1)] + [Q(0)]*DEGREE
    require(multiply(leading,reciprocal) == unit, 'bad reciprocal series')
    delta_power, error_power = [unit], [unit]
    for _ in range(DEGREE//2):
        delta_power.append(multiply(delta_power[-1],linear_deficit))
        error_power.append(multiply(error_power[-1],error_absolute))
    correction = [Q(0)] * (DEGREE+1)
    inv_power = unit
    for r in range(1,DEGREE//2+1):
        inv_power = multiply(inv_power,reciprocal)
        gain = [sum((-1)**k*k*weights[k-SHIFT]*inv_power[k-m]
                    for k in range(max(SHIFT,m),DEGREE+1))/r for m in range(DEGREE+1)]
        main = sum(g*d for g,d in zip(gain,delta_power[r]))
        if r == 1:
            correction[1] = main
            correction[2] += sum(max(g*a,-g*b) for g,a,b in zip(gain,error_above,error_below))
            continue
        correction[r] += max(Q(0), main)
        for j in range(1,r+1):
            absolute = multiply(delta_power[r-j],error_power[j])
            correction[r+j] += comb(r,j)*sum(abs(g)*a for g,a in zip(gain,absolute))
    require(all(x >= 0 for x in correction[2:]), 'higher corrections must be nonnegative')
    # The signed linear term is retained. The bound is convex for S >= 0.
    def upper(bound):
        s = Q(3,bound)
        return max(value,value+sum(a*s**k for k,a in enumerate(correction)))
    return upper, vector, value, correction, leading, linear_deficit, error_below, error_above


def independent_counts(distinct, tied):
    for k in range(8):
        pairs = list(combinations(range(k),2))
        masks = [sum(1<<j for j,(a,b) in enumerate(pairs) if p[a] > p[b])
                 for p in permutations(range(k))]
        count = sum((a&b)==a for a in masks for b in masks)
        require(count == distinct[k], f'weak-order interval cross-check at {k}')
    for k in range(2,6):
        count = 0
        pairs = list(combinations(range(k),2))
        for repeat in range(k-1):
            for p in set(permutations([*range(k-1),repeat])):
                forbidden = [(a,b) for a,b in pairs if p[a]<=p[b]]
                count += sum(all(q[a]>q[b] for a,b in forbidden) for q in permutations(range(k)))
        require(count == tied[k], f'one-tie rank cross-check at {k}')


def small_box_controls(leading, slope, error_below, error_above):
    # Count actual antichains independently, including mixed coordinate ties.
    for sides in ((3,3,3),(3,3,4),(3,4,4)):
        a,b,c = sides
        points = list(product(*(range(n) for n in sides)))
        s = sum(Q(1,h) for h in sides)
        for k in range(2,4):
            count=sum(all(not all(u<=v for u,v in zip(x,y)) and not all(v<=u for u,v in zip(x,y))
                          for x,y in combinations(subset,2)) for subset in combinations(points,k))
            e = Q(count,(a*b*c)**k)
            delta = leading[k]-e
            rho = delta - slope[k]*s
            require(0<=delta<=leading[k]*comb(k,2)*s, f'coefficient bound in {sides}, degree {k}')
            require(-error_below[k]*s*s<=rho<=error_above[k]*s*s,
                    f'one-tie remainder bound in {sides}, degree {k}')


def main():
    require(__debug__, 'run without Python optimisation')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, help='test this common side bound instead of finding the boundary')
    args = parser.parse_args()
    if args.bound is not None:
        require(args.bound>=DEGREE, 'bound is below degree 14')
    distinct, tied = zip(*rank_counts(DEGREE))
    require(distinct == INTERVAL_COUNTS, 'A007767 count mismatch')
    independent_counts(distinct,tied)
    upper,vector,value,terms,leading,slope,below,above = envelope(distinct,tied)
    small_box_controls(leading,slope,below,above)
    if args.bound is None:
        low, high = DEGREE-1, DEGREE
        while upper(high)>=0:
            low,high=high,2*high
        while high-low>1:
            mid=(low+high)//2
            if upper(mid)<0:
                high=mid
            else:
                low=mid
        bound=high
        require(bound>DEGREE and upper(bound-1)>=0, 'boundary rejection failed')
    else:
        bound=args.bound
    result=upper(bound)
    require(result<0,f'bound {bound} refused: upper bound is nonnegative')
    print(json.dumps({'bound':bound,'order':ORDER,'shift':SHIFT,'counts':distinct,'tie_counts':tied,
                      'witness':vector,'limiting_form':value,'correction_by_degree':terms,
                      'quadratic_upper_bound':result,'previous_bound_upper_bound':upper(bound-1),
                      'controls':{'weak_order_through':7,'ties_through':5,'finite_boxes':3}},default=str))


if __name__ == '__main__':
    main()
