#!/usr/bin/env python3
"""Check the four-chain non-real-rootedness certificates using exact integers."""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from collections import Counter
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess

CAP = 17
SOURCE = Path(__file__).resolve().parent

def require(ok, message):
    if not ok:
        raise ValueError(message)

def width(b, c):
    if not b:
        return 0
    return 4*b - max(0, 2-(c-b))

def load_counts(text):
    require(comb(4*CAP**2,CAP) < 2**128, "Census coefficient bound exceeds 128 bits.")
    expected = {(b,c) for b in range(CAP+1) for c in range(b,CAP+1)}
    rows = {}
    for line in text.splitlines():
        values = list(map(int,line.split()))
        require(len(values)==CAP+3, "Malformed census row.")
        b,c,*counts = values
        require((b,c) in expected and (b,c) not in rows, "Unexpected or duplicate census pair.")
        degree = min(CAP, width(b,c))
        require(counts[0]==1 and
                all(0<n<=comb(4*b*c,k) for k,n in enumerate(counts[:degree+1])) and
                not any(counts[degree+1:]), "Invalid census width or coefficient bound.")
        rows[b,c] = counts
    require(rows.keys()==expected, "Incomplete census pair inventory.")
    return rows | {(c,b):row for (b,c),row in rows.items()}

def direct_antichains(b, c):
    points = list(product(range(2),range(2),range(b),range(c)))
    conflicts = [sum(1<<j for j,q in enumerate(points)
                     if all(x<=y for x,y in zip(p,q)) or all(y<=x for x,y in zip(p,q)))
                 for p in points]
    counts = Counter()
    def visit(available, size):
        counts[size] += 1
        while available:
            bit = available & -available
            available ^= bit
            visit(available & ~conflicts[bit.bit_length()-1],size+1)
    visit((1<<len(points))-1,0)
    return [counts[k] for k in range(CAP+1)]

def cross_check(rows):
    pairs = [(0,0),(1,1),(1,3),(2,2),(2,3),(2,4),(3,3),(3,4)]
    for b,c in pairs:
        require(rows[b,c]==direct_antichains(b,c), f"Direct census mismatch at {(b,c)}.")
    return len(pairs)

def compression(rows, degree):
    table = []
    for k in range(degree+1):
        cells = []
        for i,j in product(range(k+1),repeat=2):
            n = sum((-1)**(i-u+j-v)*comb(i,u)*comb(j,v)*rows[u,v][k]
                    for u in range(i+1) for v in range(j+1))
            require(n>=0, "Negative occupied-level count.")
            if n:
                cells.append((i,j,n))
        table.append(cells)
    return table

def coefficient_function(table):
    @cache
    def left(b):
        weights = [comb(b,i) for i in range(len(table))]
        expanded = []
        for cells in table:
            coefficients = [0]*len(table)
            for i,j,n in cells:
                coefficients[j] += weights[i]*n
            expanded.append(coefficients)
        return expanded

    @cache
    def choose(c):
        return [comb(c,j) for j in range(len(table))]

    def counts(b,c,degree):
        return [sum(u*v for u,v in zip(row,choose(c))) for row in left(b)[:degree+1]]
    return counts

def determinant(matrix):
    a = [list(row) for row in matrix]
    sign, previous = 1, 1
    for k in range(len(a)-1):
        pivot_row = next((i for i in range(k,len(a)) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k],a[pivot_row] = a[pivot_row],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j], remainder = divmod(pivot*a[i][j]-a[i][k]*a[k][j],previous)
                require(remainder==0, "Inexact Bareiss division.")
        previous = pivot
    return sign*a[-1][-1]

def hankel(counts, b, c, order, shift):
    last = 2*order-2+shift
    coefficients = [(-1)**k*n for k,n in enumerate(counts(b,c,last))]
    sums = [width(b,c)]
    for k in range(1,last+1):
        sums.append(-k*coefficients[k]-sum(coefficients[j]*sums[k-j] for j in range(1,k)))
    return determinant([[sums[i+j+shift] for j in range(order)] for i in range(order)])

def forward(values):
    values = list(values)
    coefficients = []
    while values:
        coefficients.append(values[0])
        values = [n-p for p,n in zip(values, values[1:])]
    return coefficients

def newton_rectangle(rows):
    x_differences = [forward(row) for row in rows]
    return [forward(row[i] for row in x_differences if len(row)>i)
            for i in range(len(x_differences[0]))]

def require_sign(coefficients):
    require(coefficients and coefficients[0]<0 and all(c<=0 for c in coefficients),
            "Invalid Newton coefficient signs.")

def check_certificates(counts):
    reports = []
    for b,c,order,shift in ((2,2,5,0),(2,3,5,0),(3,3,7,1),(3,4,7,1)):
        value = hankel(counts,b,c,order,shift)
        require(value<0, f"Boundary determinant at {(b,c)} is not negative.")
        reports.append({'point':[b,c],'order':order,'shift':shift,'determinant':str(value)})

    def line(label, point, order, shift, degree):
        assert degree >= 0
        values = [hankel(counts,*point(x),order,shift) for x in range(degree+1)]
        coefficients = forward(values)
        require_sign(coefficients)
        reports.append({'region':label,'order':order,'shift':shift,'nodes':len(values),
                        'degree_bound':degree,'constant':str(coefficients[0])})

    line("b=2,c>=4",lambda x:(2,4+x),7,0,42)
    for gap in (0,1):
        line(f"b>=4,c=b+{gap}",lambda x:(4+x,4+x+gap),8,1,128)
    for b in range(3,10):
        order = 7 if b==3 else 8
        line(f"b={b},c>=b+2",lambda x:(b,b+2+x),order,1,order**2)

    rows = [[hankel(counts,10+x,12+x+y,8,1) for x in range(129-y)] for y in range(65)]
    grid = newton_rectangle(rows)
    nodes = sum(map(len,rows))
    require(nodes==sum(map(len,grid))==6305, "Invalid orthant node count.")
    require(all(len(row)==min(64,128-i)+1 for i,row in enumerate(grid)),
            "Invalid lower set.")
    for x,y in ((0,0),(15,13),(64,64),(100,20)):
        restored = sum(n*comb(x,i)*comb(y,j) for i,terms in enumerate(grid[:x+1])
                       for j,n in enumerate(terms[:y+1]))
        require(restored==rows[y][x], "Newton reconstruction mismatch.")
    require_sign([n for terms in grid for n in terms])
    reports.append({'region':'b>=10,c>=b+2','order':8,'shift':1,'nodes':nodes,
                    'total_degree_bound':128,'y_degree_bound':64,'constant':str(grid[0][0])})
    return reports

def main():
    with TemporaryDirectory(prefix='four-chains-') as tmp:
        executable = Path(tmp)/'count'
        subprocess.run(['g++','-std=c++17','-O3',str(SOURCE/'count.cpp'),'-o',str(executable)],check=True)
        output = subprocess.check_output([str(executable)],text=True)
    rows = load_counts(output)
    direct = cross_check(rows)
    table = compression(rows,15)
    counts = coefficient_function(table)
    for (b,c),row in rows.items():
        require(counts(b,c,15)==row[:16], "Compressed coefficient reconstruction mismatch.")
    require(determinant([[0,1],[1,0]])==-1 and determinant([[1,1],[1,1]])==0,
            "Bareiss pivot controls failed.")
    reports = check_certificates(counts)
    print(json.dumps({'status':'verified','unordered_census_pairs':sum(b<=c for b,c in rows),
                      'direct_censuses':direct,'certificates':reports},indent=2))

if __name__=='__main__':
    try:
        main()
    except (ValueError, subprocess.CalledProcessError, OSError) as exc:
        raise SystemExit(f"Verification failed. {exc}") from exc
