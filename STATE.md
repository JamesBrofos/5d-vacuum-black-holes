# Study state

**Updated 11:45 UTC on 28 November 2026.** Research stopped at the 135M-token cutoff. The 3,206-job Lean build passed. Branch `joint-balance-2026-11-28` starts at `2341649`. The previous four-rod study is recorded in the [overnight report](REPORT-2026-11-28-overnight.md). [Joint-balance report](REPORT-2026-11-28.md) · [Result register](RESULTS.md) · [Run brief](briefs/2026-11-28-joint-balance.md)

## Four rods

For every integer \(n\ne0\), the 2021 moduli equations, positive lengths and three strict axis signs imply \(C>0\) for unrestricted spins. The geometric exclusion uses the paper’s smooth-corner matching law and general rod solution. The matrix reduction, endpoint signs and \(\rho>2\) for \(|n|\ge3\) are in Lean, provisional: awaiting user review. The reference balanced ring has \(n=0,F=0\) and \(C=0\). [Scope](notes/statement.md) · [Reduction](notes/four-rod-reduction.md)

## Five rods

The order is \(L,H,D,E,R\) with finite vectors \((n,1),(n-1,1)\). **Exact computation:** no simultaneous balance exists at any integer winding on \(j_2=0\). The winding-one theorem starts from the original spectral matrix in Lean, provisional: awaiting user review. There \(X,X+t>0\) on signed data, but fully admissible data can have \(N<0\). [Winding one](notes/five-rod-singly-spinning.md) · [Nonpositive winding](notes/five-rod-nonpositive-winding.md) · [Positive winding](notes/five-rod-positive-winding.md)

**Unrestricted spins remain open.** Both corners can balance individually on analytic families with both spins nonzero. For winding one, the complementary relative infimum on either surface is zero. The same holds on the inner-balanced surface at winding zero. On the certified extremal approaches the remaining raw gap tends to \(5/2\) and 2, respectively. All other winding minima are finite-sample values. [Extremal families](notes/five-rod-extremal-surfaces.md) · [Zero winding](notes/five-rod-zero-extremal.md) · [Two-spin perturbations](notes/five-rod-two-spin-branches.md) · [Surface map](notes/five-rod-surface-map.md)

The general matrix reduction covers all eight residues, both-end gauge limits and the charges. The two coupled residue products, two-spin discriminant, finite E-collapse bound and nonextremal Myers–Perry double-collapse theorem are in Lean, provisional: awaiting user review. Exact arguments exclude accumulation at every admissible finite single-rod limit. An opposite-side five-rod survey and the matching literature search are complete. [Discriminant](notes/five-rod-discriminant.md) · [Single collapse](notes/five-rod-d-collapse.md) · [Double collapse](notes/five-rod-double-collapse.md) · [Opposite order](notes/five-rod-split.md) · [Literature](notes/five-rod-literature.md)

## Next assignments

| Task | Status and next action |
|---|---|
| A | Complete. For formal coverage at every winding, port the nonpositive resultant and positive integer coefficient certificates to Lean. |
| B | Complete. Target two-spin continuation at the remaining projected parameter values, especially outer-balanced data away from winding one. Preserve raw gaps and full signature checks at every threshold. |
| C | The all-spin product identities and discriminant are complete. On the remaining two-spin region, combine the lower D gauge and time skew entries with the projected inequality. |
| D | Complete. No matching published regular construction identified in the review. |
| E | Matrix reduction and opposite-order survey complete. The single-spin obstruction covers all windings. The interior and extremal boundary with two spins remain the principal open cases. |
