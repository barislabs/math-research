# Count and projection provenance

[Machine-readable provenance](data/provenance.json) gives the SHA256 of
the canonical consolidated count table, which has 1,119 rows. The first
thirteen degrees are indexed by the number of occupied ranks on each
axis. Degrees 0 through 12 each have one witness file. Degree 13 combines
twelve successful grouped-counter slices. For minimum ranks 1 through 11
there is one file per minimum, and one more covers minima 12 and 13.
The full check regenerates these counts with Python and the enclosed C++ counter, and
checks the exact contents and inventory of every slice.

The side-7 projection and the two distinct-rank controls came from
separate counters. The three high-rank projections fix the first side at
8, 10, or 12 and separately count the degree-13 terms for which each of
the two remaining occupied-coordinate counts is 12 or 13. The side-8
receipt came from a fixed-colour two-layer streaming counter. The
side-10 and side-12 receipts came from disk-sharded fixed-colour counters.
Side 12 resumed from its completed degree-9 states after a spool cap.
These counters used fixed actual first coordinates, in place of the grouped
first-coordinate states. They share the final pair identities. The raw numeric stdout receipts
and exact digests are included. The clean verifier checks all twelve
projected counts by weighting the consolidated table with the binomial
on the fixed side. The costly fixed-colour outputs are included as previously generated control receipts.

The two sign implementations reuse the same rank counts. One uses
Newton recurrences, Bareiss elimination and forward differences. The
other uses a log-partition expansion, signed subsets and Pascal
inversion, starting at a different grid origin. Held values were prepared
with exact recurrence and fraction-free elimination in Python, evaluated
directly outside the grids, and are checked as well as the complete
interpolation tensor.
