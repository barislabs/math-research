# Partition ratios by parity

[Research note](NOTE.md)

Use Python 3.9 or later from this directory. The checks use the standard library, print to stdout, and leave the directory unchanged.

- Quick check against brute enumeration through $n=20$.

  ```sh
  python3 -B check.py --small
  ```

- Full coefficient check and ratio summary through $n=1300$.

  ```sh
  python3 -B check.py --full
  ```

- Exact coefficients as tab-separated values.

  ```sh
  python3 -B check.py --full --table
  ```
