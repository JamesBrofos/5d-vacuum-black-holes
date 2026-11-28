# Study state

**Updated 13:28 UTC on 28 November 2026.** The two-spin run began at 12:05:01 UTC and runs until 22:05:01 UTC. Branch `two-spin-2026-11-28` starts at `b373bc4`. The starting Lean build passed 3,206 jobs and the independent matrix checker passed. [Current report](REPORT-2026-11-28-two-spin.md) · [Two-spin brief](briefs/2026-11-28-two-spin.md) · [Joint-balance report](REPORT-2026-11-28.md) · [Result register](RESULTS.md)

## Four rods

For every integer \(n\ne0\), the 2021 moduli equations, positive lengths and three strict axis signs imply \(C>0\) for unrestricted spins. The geometric exclusion uses the paper’s smooth-corner matching law and general rod solution. The matrix reduction, endpoint signs and \(\rho>2\) for \(|n|\ge3\) are in Lean, provisional: awaiting user review. The reference balanced ring has \(n=0,F=0\) and \(C=0\). [Scope](notes/statement.md) · [Reduction](notes/four-rod-reduction.md)

## Five rods

The order is \(L,H,D,E,R\) with finite vectors \((n,1),(n-1,1)\). **Exact computation:** no simultaneous balance exists at any integer winding on \(j_2=0\). The corrected matrix certificate now covers every winding. Its extra lower D sign at n≥2 is necessary for the literal extension of the winding-one hypotheses. [Counterexample and port](notes/five-rod-all-winding-matrices.md) There \(X,X+t>0\) on signed data, but fully admissible data can have \(N<0\). [Winding one](notes/five-rod-singly-spinning.md) · [Nonpositive winding](notes/five-rod-nonpositive-winding.md) · [Positive winding](notes/five-rod-positive-winding.md)

**Unrestricted spins.** The [all-integer theorem](lean/BlackLens/FiveRodOneAxesObstruction.lean) excludes joint balance at every integer winding directly from the original matrices in Lean, provisional: awaiting user review. The [outer-corner theorem](notes/five-rod-outer-gram.md) covers all lens windings and winding zero and is now in Lean, provisional: awaiting user review. A [three-axis residue argument](notes/five-rod-one-axes.md) handles winding one. The [relative bound](notes/five-rod-winding-gap.md) gives \(b_{ER}\ge(3/5)\sqrt h\) everywhere at winding zero and two. The two types of individual balance occur on analytic families with both spins nonzero. For winding one, the complementary relative infimum on either surface is zero. The same holds on the inner-balanced surface at winding zero. At winding one the sharp limiting complementary relative gap divided by √h is 5√3/4, and the free maximum has sharp constant 5√3/8, without an initial second-velocity bound. [Velocity dependence](notes/five-rod-extremal-velocity.md) · [Sharp rate](notes/five-rod-one-sharp-rate.md) All other winding minima are finite-sample values. [Extremal families](notes/five-rod-extremal-surfaces.md) · [Zero winding](notes/five-rod-zero-extremal.md) · [Two-spin perturbations](notes/five-rod-two-spin-branches.md) · [Surface map](notes/five-rod-surface-map.md)

Across every order with two finite axis rods, exact independently reviewed arguments now exclude a lens of any index greater than one. [All five-rod orders](notes/five-rod-split-lens.md) The general matrix reduction covers all eight residues, both-end gauge limits and the charges. The two coupled residue products, two-spin discriminant, finite E-collapse bound and nonextremal Myers–Perry double-collapse theorem are in Lean, provisional: awaiting user review. Exact arguments exclude accumulation at every admissible finite single-rod limit. An opposite-side five-rod survey and the matching literature search are complete. [Discriminant](notes/five-rod-discriminant.md) · [Single collapse](notes/five-rod-d-collapse.md) · [Double collapse](notes/five-rod-double-collapse.md) · [Opposite order](notes/five-rod-split.md) · [Literature](notes/five-rod-literature.md)

## Next assignments

| Task | Status and next action |
|---|---|
| A | Completed the entire five-rod all-spin theorem and witness. Extension to a zero final slope with more rods underway. |
| B | The optimized winding-zero relative rate is √3 with unrestricted second velocity, attained on h/e=3. Exterior identification complete. Reviewed full-neighborhood √h rate at winding one, with explicit constants. Both winding interiors now have exact exclusions. |
| C | Corrected all-integer port and independent cofactors completed. The 3,127-job targeted build passed. C is formalizing signed analytic boundary families. |
| D | Active. General chain products and nonzero final slope exclusion reviewed. Opposite-side single-spin exclusion reviewed for all slopes. Full split rotation now excluded for every lens index. The split bridge passed Lean. The same-side primitive-pair bridge also passed Lean, completing all five-rod lens orders. Six-rod n=2 remains under study. |
