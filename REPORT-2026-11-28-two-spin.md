# Two spins and the extremal boundary · 28 November 2026

**All five-rod black lenses are excluded** for a single nondegenerate horizon and exactly two finite axis rods in the asymptotically flat biaxisymmetric vacuum framework. For rods on opposite sides, two time evaluations and a common positive quadratic form force the horizon index \(|1-ab|\le1\). For rods on the same side, the final slope either obstructs balance or forces index one. Lean now checks the full split obstruction and the same-side family \((n,1),(n-1,1)\) for every integer winding and both spins, **provisional: awaiting user review**. The general primitive same-side matrix bridge is still being formalized. [Split Lean theorem](lean/BlackLens/SplitLatticeMatrices.lean) · [All orders](notes/five-rod-split-lens.md) · [Same-side Lean theorem](lean/BlackLens/FiveRodOneAxesObstruction.lean)

| Winding | Relative cone-angle mismatch |
|---|---|
| \(n\le-1\) or \(n\ge2\) | The outer residue ratio is at least \((\lvert n-1\rvert+\sqrt{(h+d+e)/(1+d+e)})^2\). The outer corner alone fails. [Lean bound](lean/BlackLens/FiveRodOuterRelative.lean) |
| \(n=0\) | \(b_{ER}\ge3\sqrt h/5\) globally. The inner corner can balance with \(b_{ER}\to0\) at extremality. [Exact family](notes/five-rod-zero-extremal.md) |
| \(n=1\) | Either corner can balance separately. For bounded second velocity the sharp limiting lower bound on the complementary \(\lvert b\rvert/\sqrt h\) is \(5\sqrt3/4\). With both corners free the sharp bound on their maximum is \(5\sqrt3/8\). Both spins can be nonzero. [Reviewed exact proof](notes/five-rod-one-sharp-rate.md) |

**Boundary and search.** Exterior-axis matrices converge away from the collapsed endpoint to the singly spinning extremal Myers–Perry data. On the certified branches the area inferred from left-end matching is asymptotic to \(2\pi^2\sqrt h\). A regular degenerate horizon remains open. No discovery threshold hit occurred in 2,048 numerical interior corrections. [Exterior and area](notes/five-rod-extremal-exterior.md) · [Search](notes/five-rod-two-spin-interior.md)

**Singly spinning.** The literal extension of the winding-one assumptions fails at \(n=2\) over ℚ(√55). Its lower D sign fails. The corrected certificate requires this sign only for \(n\ge2\). Independent FLINT checked both nonpositive-winding Bézout pairs. The all-integer matrix theorem and the counterexample both passed Lean, provisional: awaiting user review. The sampled positive-winding discriminant supplied no global sign certificate. [Counterexample and corrected theorem](notes/five-rod-all-winding-matrices.md)

**Backlog.** For arbitrary primitive same-side rods the corner product is the squared lattice determinant times the pressure at the cumulative length. A nonzero terminal slope obstructs outer balance when both terminal vector components are nonzero. For standard terminal slopes 1,0 joint balance requires \(h<1/16\). The opposite order excludes joint balance on both single-spin slices, for all slope pairs. These are independently reviewed exact results. [General chains](notes/axis-corner-unimodular.md) · [Small horizons](notes/six-rod-terminal-zero.md) · [Opposite order](notes/five-rod-split-one-spin.md)

**Run in progress.** 12:05:01–22:05:01 UTC on `two-spin-2026-11-28`, based at `b373bc4`, brief and independent checker in `bcb9e0d`. Main theorem `708fd99`, quantitative bound `4df2b0d`, single-spin ports `59b1a25` and `3ee1e4a`, general chains `7fcce1f`, split order `109ced4`. Work continues on the primitive same-side matrix bridge, the exceptional six-rod case and signed Lean boundary families. [Commit record and research log](log/2026-11-28.md#two-spin-run)

| Task | Wall time through 12:51 UTC | Uncached input | Output | Total including cached input |
|---|---:|---:|---:|---:|
| A | 34 min | 271,277 | 123,012 | 20,805,425 |
| B | 46 min | 313,307 | 82,435 | 10,560,606 |
| C | 46 min | 268,792 | 146,240 | 30,596,408 |
| D | 19 min | 251,819 | 92,236 | 17,315,063 |
| Shared direction and cross-task proofs | 46 min | 336,235 | 147,243 | 39,093,398 |
