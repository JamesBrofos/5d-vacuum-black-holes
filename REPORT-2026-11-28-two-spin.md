# Two spins and the extremal boundary · 28 November 2026

**All five-rod black lenses are excluded** for a single nondegenerate horizon and exactly two finite axis rods in the asymptotically flat biaxisymmetric vacuum framework. For rods on opposite sides, two time evaluations and a common positive quadratic form force the horizon index \(|1-ab|\le1\). For rods on the same side, the final slope either obstructs balance or forces index one. Lean checks all three horizon positions, arbitrary smooth-corner rod vectors and unrestricted spins from the original signed matrices, **provisional: awaiting user review**. [Split Lean theorem](lean/BlackLens/SplitLatticeMatrices.lean) · [All orders](notes/five-rod-split-lens.md) · [Same-side Lean theorem](lean/BlackLens/SameSidePairLens.lean)

| Winding | Relative cone-angle mismatch |
|---|---|
| \(n\le-1\) or \(n\ge2\) | The outer residue ratio is at least \((\lvert n-1\rvert+\sqrt{(h+d+e)/(1+d+e)})^2\). The outer corner alone fails. At n=2 the larger mismatch divided by √h diverges at the specified extremal collapse. [Extremal proof](notes/five-rod-two-extremal-rate.md) · [Lean bound](lean/BlackLens/FiveRodOuterRelative.lean) |
| \(n=0\) | \(b_{ER}\ge3\sqrt h/5\) globally. The sharp extremal bound for the free maximum, and for the outer gap on the inner-balanced surface, is √3 times √h to leading order. [Reviewed exact proof](notes/five-rod-zero-sharp-rate.md) |
| \(n=1\) | Either corner can balance separately. The sharp limiting lower bound on the complementary \(\lvert b\rvert/\sqrt h\) is \(5\sqrt3/4\). With both corners free the sharp bound on their maximum is \(5\sqrt3/8\). Lean attains the sharp rate with both spins nonzero. [Fixed nonzero velocity](notes/five-rod-fixed-velocity.md) · [Sharp rate](notes/five-rod-one-sharp-rate.md) · [Velocity dependence](notes/five-rod-extremal-velocity.md) |

**Boundary and search.** Exterior-axis matrices converge away from the collapsed endpoint to the singly spinning extremal Myers–Perry data. At every winding the inferred area tends to zero throughout the specified extremal collapse. If both gaps vanish at n=0,1 and the second velocity tends to |v|<1, its leading value is 2π²√h/√(1−v²). A regular degenerate horizon remains open. No discovery threshold hit occurred in 2,048 numerical interior corrections. [Exterior](notes/five-rod-extremal-exterior.md) · [Area law](notes/five-rod-area-bound.md) · [Search](notes/five-rod-two-spin-interior.md)

**Singly spinning.** The literal extension of the winding-one assumptions fails at \(n=2\) over ℚ(√55). Its lower D sign fails. The corrected certificate requires this sign only for \(n\ge2\). Independent FLINT checked both nonpositive-winding Bézout pairs. The all-integer matrix theorem and the counterexample both passed Lean, provisional: awaiting user review. The sampled positive-winding discriminant supplied no global sign certificate. [Counterexample and corrected theorem](notes/five-rod-all-winding-matrices.md)

**Backlog.** For arbitrary primitive same-side rods the corner product is the squared lattice determinant times the pressure at the cumulative length. A nonzero terminal slope obstructs outer balance when both terminal vector components are nonzero. The six-rod slopes 2,1,0 cannot jointly balance on the single-spin slice. A 3,245-row two-spin survey found no candidate. [Six-rod theorem](notes/six-rod-singly-spinning.md) The opposite order excludes joint balance on both single-spin slices, for all slope pairs. These are independently reviewed exact results. [General chains](notes/axis-corner-unimodular.md) · [Small horizons](notes/six-rod-terminal-zero.md) · [Opposite order](notes/five-rod-split-one-spin.md)

**Handoff to the general conjecture.** 12:05:01–22:05:01 UTC on `two-spin-2026-11-28`, based at `b373bc4`, brief and independent checker in `bcb9e0d`. Main theorem `708fd99`, quantitative bound `4df2b0d`, single-spin ports `59b1a25` and `3ee1e4a`, general chains `7fcce1f`, all-order proof `7e1483c`, split Lean theorem `2953a9e`. Primitive same-side theorem `6482a87`, fixed-velocity examples `1447c1e`, winding-two boundary obstruction `f15c6fc` and six-rod one-spin result `1331ecf`. The signed winding-one sequences now satisfy all five open-rod inequalities in Lean. The user redirected the remaining time to the [general conjecture](REPORT-2026-11-28-general.md). [Commit record and research log](log/2026-11-28.md#two-spin-run)

| Task | Wall time through 13:42 UTC | Uncached input | Output | Total including cached input |
|---|---:|---:|---:|---:|
| A | 37 min active | 271,277 | 123,012 | 20,805,425 |
| B | 97 min | 846,628 | 267,951 | 43,787,859 |
| C | 53 min | 283,008 | 157,936 | 35,980,400 |
| D | 70 min | 802,067 | 387,903 | 69,859,154 |
| Shared direction and cross-task proofs | 97 min | 1,179,784 | 591,054 | 148,451,030 |
| **Total** | **97 min elapsed** | **3,382,764** | **1,527,856** | **318,883,868** |
