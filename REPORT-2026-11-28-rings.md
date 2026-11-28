# Single-horizon ring classification · paused 28 November 2026

**Every fully balanced primitive one-sided ring has exactly one finite axis. If either physical spin vanishes, the classification holds for every placement.** These are native Lean theorems. In the published analytic vacuum class with a single nondegenerate horizon, their geometric corollaries give Myers–Perry or Pomeransky–Sen’kov in those sectors. The literal signed system without the primitive lattice has an exact rational counterexample. New Lean results are provisional pending user review. [One-sided theorem](lean/BlackLens/RingOneSidedAllSpins.lean) · [One-spin corollary](lean/BlackLens/RingOneSpinExteriorClassification.lean) · [Lattice counterexample](notes/ring-target-lattice.md)

**Every six-rod ring with extra axes is excluded. Only one seven-rod diagram remains**, up to signs and reflection: \(L,R,(1,1),(2,1),H,(2,1),R\), with \(2j_1+j_2\ne0\). These are independently reviewed hand proofs with exact checks. At any count, two axes on the side with the smaller exterior residue exclude balance. With a longer list the first two axes must be the opposite exterior and a diagonal. All remaining diagrams are split, doubly spinning, and have \(0<h<1/50\). Lean also bounds the projected spin strictly below both exterior spin magnitudes. The general primitive classification remains open. [Six rods](notes/ring-split-six-classification.md) · [Doubleton](notes/ring-smaller-doubleton-classification.md) · [Three corners](notes/ring-split-first-time.md) · [Seven-rod cancellation](notes/ring-seven-zero-classification.md)

**Numerical.** No discovery-rule candidate appeared. On the remaining diagram, two interval-enclosed solutions balanced three corners and retained fourth gaps of 0.733 and 0.771. These controls and the proposed quantitative projection gap await independent review. The next step is to constrain that fourth gap while retaining both horizon time residues. [Search and replay](notes/ring-three-one-search-pause.md) · [Pending bound](notes/ring-seven-projection-gap.md)

**Local commits.** Branch `rings-2026-11-28` starts at `10544b0`. Milestones include `3f4d64d` (one-sided Lean), `74e26ff` (one spin), `fba9d58` (six rods), `192b044` (doubleton), `d5a09e9` and `8a92781` (seven rods), `b0f7239` (three corners), and `84037dc` (singleton inverse). [Handoff and drafts](STATE.md) · [Full ledger](RESULTS.md)

| Task | Activity span (h:mm) | Uncached input | Output | Total incl. cached |
| --- | ---: | ---: | ---: | ---: |
| A · split proofs | 3:22 | 650,914 | 527,827 | 89,202,677 |
| B · one-sided proofs and inverse | 3:19 | 535,314 | 429,825 | 67,703,571 |
| C · search and earlier local merge | 1:24 | 336,383 | 125,521 | 44,199,248 |
| D · Lean | 3:17 | 1,298,815 | 392,103 | 129,132,966 |
| Independent reviews | 3:19 | 2,970,205 | 352,246 | 62,328,019 |
| Director and shared checks | 3:22 | 4,717,267 | 1,754,086 | 565,438,521 |
| **Total** | **3:22 elapsed** | **10,508,898** | **3,581,608** | **958,005,002** |

Repository usage from 17:10:30 to the pause at 20:32:40 UTC. Spans overlap and run from first to last recorded activity in each group. [Token accounting script](scripts/token_usage.py)

**Final verification passed.** `./check.sh` built all 3,750 jobs. Both `scripts/independent_reduction_check.py` and `scripts/independent_five_rod_check.py` passed.
