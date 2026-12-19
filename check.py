"""Run from the repository root with Python 3.10+ and no third-party packages."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CASES = {
    'nine-bases': ['verify.py'],
    'perfect-powers': ['verify.py', 'verify_sharp.py', 'check_forest.py'],
    'compositions': ['search_compositions.py --check', 'verify_short.py',
                     'next/verify_gap_proof.py', 'next/independent.py', 'next/triples.py',
                     'next/verify_smoothing.py', 'next/verify_quadratic.py'],
}
THEOREMS = {
    'Diagonal': 'PowerDiagonal.diagonal_sparse_deletions',
    'BoradeMayle': 'Repdigits.classification',
}


def run_lean():
    for name, theorem in THEOREMS.items():
        cmd = ['lake', 'env', 'lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
               '-DwarningAsError=true', f'Proofs/{name}.lean']
        print(' '.join(cmd), flush=True)
        result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding='utf-8')
        print(result.stdout, flush=True)
        result.check_returncode()
        audit = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        if len(audit) != result.stdout.count('depends on axioms:'):
            raise RuntimeError('Unrecognised axiom output')
        if theorem not in dict(audit):
            raise RuntimeError(f'Missing axiom audit for {theorem}')
        for declaration, listing in audit:
            axioms = {a.strip() for a in listing.split(',')}
            if axioms - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise RuntimeError(f'Unexpected axioms for {declaration}: {listing}')


def run_cases(groups):
    for group in groups:
        for step in CASES[group]:
            print(f'Checking {group}/{step}', flush=True)
            subprocess.run([sys.executable, '-E', '-B', *step.split()], check=True,
                           cwd=ROOT / group)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('suite', nargs='?', default='all',
                        choices=['all', 'lean', 'python', *CASES])
    suite = parser.parse_args().suite
    if suite in ('all', 'lean'):
        run_lean()
    if suite != 'lean':
        run_cases(CASES if suite in ('all', 'python') else [suite])
    print(f'Passed {suite} checks.')
