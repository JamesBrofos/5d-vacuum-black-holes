# Two-spin interior search at winding zero and one

**Numerical, independently replayed.** For each winding, 1,024 root corrections targeted both relative gaps and the six lower gauge entries. Each start fixes the horizon length and one of four other controls. The initial points have both spins nonzero and were taken from the prior surface survey. The horizon-length sampling formula reaches down to 0.00999. The best accepted points occurred at horizon lengths 0.01065 and 0.02033. A signed point with all twelve skew entries and both relative gaps within the discovery tolerance would have stopped the search immediately. No such point appeared.

| Winding | Matrix evaluations | Distinct signed iterates with all skew entries within tolerance | Best verified maximum absolute relative gap |
|---|---:|---:|---:|
| 0 | 129,068 | 600 | 0.18112541 |
| 1 | 115,822 | 757 | 0.39494434 |

The finite-precision solver checks all eight residue signs as in (19)–(20) of the black-lens paper. A point improves the recorded optimum only if it also passes the numerical test on all five open rods. The finite sample establishes no continuum minimum. Both windings have certified signed families whose two relative mismatches tend to zero as the horizon and both finite rods collapse. The winding-zero ring with E deleted gives an exact balance control. Reproduce both records with `uv run python scripts/five_rod_interior_two_spin.py --power 10 --directory data/five-rod-two-spin-interior`. [Search](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_interior_two_spin.py) · [Winding zero](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/five-rod-two-spin-interior/interior-n+0.json) · [Winding one](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/data/five-rod-two-spin-interior/interior-n+1.json) · [Boundary controls](five-rod-extremal-surfaces.md)
