# Largest adjacent jumps in 132-avoiding permutations

[Research note](NOTE.md)

Use Python 3.9 or later from this directory. The checks use the standard library, print to stdout, and leave the directory unchanged.

- Quick check against brute permutations through $n=5$, with exact limiting probabilities.

  ```sh
  python3 -B check.py --small
  ```

- Full check against brute permutations through $n=8$. The six survival thresholds are evaluated at powers of two through 2048.

  ```sh
  python3 -B check.py --full
  ```

- Exact finite survival counts as tab-separated values.

  ```sh
  python3 -B check.py --full --table
  ```
