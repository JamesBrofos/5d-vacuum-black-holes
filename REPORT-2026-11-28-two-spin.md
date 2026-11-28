# Five-rod two-spin study · 28 November 2026

**Exact result, independently reviewed.** In the order \(L,H,(n,1),(n-1,1),R\), **joint balance is impossible at every integer winding**, with both angular momenta unrestricted. For \(n\ne1\) Lean proves that the outer corner alone fails (provisional: awaiting user review). Winding one uses all three axial rows D, E and R. This excludes a regular vacuum black lens with this rod order under the nondegenerate rod framework of the 2020 paper. The proof applies spectral symmetry and endpoint signs to three rows of the original right-axis matrix. [Outer-corner proof](notes/five-rod-outer-gram.md) · [Winding-one proof](notes/five-rod-one-axes.md)

| Winding | Two-spin status |
|---|---|
| \(n\le-1\) or \(n\ge2\) | The outer residue ratio is at least \((\lvert n-1\rvert+\sqrt h)^2\). This covers every lens winding in this family. |
| \(n=0\) | The full-neighborhood bound \(b_{ER}\ge(3/5)\sqrt h\) excludes balance at positive lengths. The relative gap can approach zero at extremality. [Bound](notes/five-rod-winding-gap.md) |
| \(n=1\) | Joint balance excluded. Either corner separately balances with both spins nonzero. The complementary relative infimum is zero on each surface. |

**Singly spinning Lean port.** The literal all-integer extension of the winding-one theorem is false. An exact winding-two point in ℚ(√55) balances both corners under the two-sign, four-matrix-entry hypotheses. Its lower D residue is negative, its left axis sign fails and the spectral matrix lacks full symmetry. Lean verifies the counterexample (provisional: awaiting user review). The corrected port retains the lower D sign at positive lens windings. [Counterexample and matrix bridge](notes/five-rod-all-winding-matrices.md)

**Other exact results.** The first time skew signs both corner-pressure corrections. The lower D gauge and compactness of the spatial variables exclude small-second-spin joint limits uniformly on compact sets of positive lengths. [Time skew](notes/five-rod-time-pressure.md) · [Compactness theorem](notes/five-rod-small-second-spin.md)

**Run active.** The run started at 12:05:01 UTC and is scheduled through 22:05:01 UTC on `two-spin-2026-11-28`, based on `b373bc4`. The independent checker and 3,206-job Lean build passed at launch. A completed the lens theorem in Lean, including the winding-two witness and deleted-ring control. The full build passed 3,216 jobs. Two winding-one quantitative extremal estimates are in fresh review. C is porting the corrected singly spinning result. [Run brief](briefs/2026-11-28-two-spin.md) · [Research log](log/2026-11-28.md#two-spin-run)

At winding one an independently reviewed time/axis minor excludes joint balance if \(h+j_2f_0^L\ge1/4\). At extremal collapse with \(f_0^L\to0\), the second spin is \(o(h)\). The exterior matrices on both axes converge away from the merger to the singly spinning extremal Myers–Perry data. On the three certified branches the area required by smooth left-end matching is asymptotic to \(2\pi^2\sqrt h\). A regular degenerate spacetime remains an open geometric question. [Winding-one test](notes/five-rod-one-gram.md) · [Second-spin bound](notes/five-rod-left-spin-bound.md) · [Exterior and area](notes/five-rod-extremal-exterior.md)
