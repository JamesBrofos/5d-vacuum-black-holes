# Boundary regularity of the Belinski–Zakharov frame

**Status. Hand proofs and exact controls.** The first obstruction is already present in the five-dimensional Schwarzschild–Tangherlini exterior. No fundamental frame can be continuously differentiable in the Weyl variables `(ρ²,z)` through a rod endpoint for generic fixed spectral parameter. LT use continuity there, in (104). The Tangherlini frame satisfies (104). The stronger interpretation of smoothness would exclude a regular member of the class and is unnecessary for the matrix identities. This note concerns the local analytic input and exact examples. The global choice of normalization and the matching at spatial infinity are separate arguments.

Equation and page numbers for LT refer to [Lucietti and Tomlinson, arXiv:2008.12761v2](https://arxiv.org/pdf/2008.12761). Write `t=ρ²`, `λ=μ` for the lifted spectral coordinate, and `ν` for its other value. Then `λν=−t` and `λ+ν=2(k−z)`. The plus trace on an open rod has `λ=2(k−z)`. The other trace has `λ=0`. This sheet convention agrees with LT (67)–(69), (91), irrespective of the sign of `Re(k−z)`.

## What regularity enters the classification

| LT step and page | Sufficient property | Consequence used downstream |
|---|---|---|
| (58)–(69), pp. 16–18 | Invertible parallel frame on a regular spectral patch for `ρ>0`, differentiable in the physical variables. A holomorphic frame on the local lifted curve suffices. | Flatness requires the reduced Einstein equation (4) **and** (62). The trace equation gives `det Ψ=λ f(k)` wherever the frame is fundamental. |
| (70)–(75), p. 18 | The two traces agree at the nonreal ramification point, and the frame is invertible there for generic `k`. Continuation to regular real `k`, or a real limit from one side, carries the resulting identities to the real line. | The constant matrix `B=Ψ_otherᵀg⁻¹Ψ` is symmetric, the two determinant factors agree and `det B=f²`. |
| (77)–(90), pp. 19–20 | The two sheet labels describe the same frame across the moving cut. The normalized Minkowski comparison has invertible limits at both sides of infinity and tends to these uniformly along the corresponding arcs. | (89)–(90), (111)–(113) couple the left and right rod constants. LT evaluate the comparison estimates separately in each dimension, e.g. (194)–(202), pp. 35–36. |
| (91)–(103), pp. 21–22 | On each open rod, at generic `k≠z`, the plus frame has a tangential derivative and a bounded normal derivative in `t`, or any estimates giving the same trace of (64). | The explicit rod fundamental matrix is `X_a M_a(k)`, with `X_a` from (98), (100). Boundary determinant (102)–(103). The even regularity applies separately to open-rod traces. |
| (104)–(109), p. 22 | For generic `k` off the endpoints, both one-sided **plus** traces at a given geometric endpoint have the same finite value in the common Killing basis. | The transfer factors `P_a` in (106), their ordered products `Q_a` in (108), and therefore the products entering (115)–(120). Differentiability in `t` at the endpoint is unnecessary. |
| (112)–(120), pp. 23–24 | The preceding determinant, sheet symmetry, rod transfer and infinity matching hold for the same normalization. | Symmetry of `C Q₁` and `F_a`, unit determinant of `P_a`, specified determinant of `F_a`. This gives `NecessaryMatrixForm.symmetry` away from the finite nodes, after algebraic continuation. |
| (121)–(123), p. 24 | At each open rod value `z`, the two boundary limits at `k=z` coincide, with a generically invertible transition near that value. An identity on a dense subset of each rod also suffices if the physical data are continuous, since the product `F_a` has possible poles only at geometric nodes. | Together with `B` and the transfer this gives `g̊=X_a(z,z)F_a(z)` on that rod. Matching at a branch point for each **positive** `ρ` alone does not imply this iterated limit. |
| (124)–(131), p. 25, Remark 5 p. 26 | Algebra on the previous line and the physical Lorentzian or positive-definite transverse block. At the endpoints use the physical continuity and rank drop of the block. | (125),(129) are basis changes. (124),(128) give `RodEnd.components`. (126),(130) give `reciprocal`. (127),(131) express the physical signs. `RodEnd.zero` and `continuous` are geometric. The recorded rod vectors, ordered positive lengths and primitive frames in `NecessaryMatrixForm` do not follow from spectral regularity. |

There is no minimality assertion about all possible proofs here. These trace conditions suffice for this proof of the identities. In particular there is no use of a uniform `C¹` Weyl frame at a corner, an everywhere nonsingular matrix on the degenerate minus sheet, or global meromorphy at a compactified spectral infinity. The Lean field is defined in [PublishedGeometricInputs.lean](../lean/VacuumBlackHoles/PublishedGeometricInputs.lean).

## Two coordinates resolving an open rod and its spectral node

**Hand proof.** Fix an analytic open axis or nondegenerate horizon in its adapted Killing basis, with the degenerating direction last. Suppose its Gram entries are analytic in `(t,z)` and the last column vanishes at `t=0`. These hypotheses are visible in the LT normal forms (20)–(23) and (32)–(35), pp. 10–13, with analyticity of the coefficients in an analytic regular chart. Then `g=H diag(I,t)` for analytic `H`. Since `det g=−t`, `H` is invertible through the rod. Thus `Z=g_z g⁻¹=H_z H⁻¹` is analytic and `t g_t g⁻¹=t H_t H⁻¹+H E H⁻¹` is analytic, where `E` projects to the last component. This rank-one residue is generally nonzero.

Use `(λ,ν,k)` as independent local coordinates with

```
t = −λν                      z = k − (λ+ν)/2 .
```

Differentiation at fixed `k` in (61), initially away from `λ=ν` and `t=0`, gives

```
∂λ Ψ = −ν g_t g⁻¹ Ψ = (U / (2λ)) Ψ,
∂ν Ψ = −(g_z g⁻¹ / 2) Ψ.
```

In particular both equations have holomorphic coefficients at an interior ramification point `λ=ν` when `t>0`. At the open-rod node `(λ,ν)=(0,0)` the second equation remains holomorphic. On `ν=0` prescribe `Ψ=X_a(k−λ/2,k)` in the same adapted basis, with the Ernst or twist potential from LT (93)–(100). The boundary ODE (92) gives the first equation for `λ≠0`. The entries of `X_a` are analytic through `λ=0` and its determinant is `(-1)^(D−3) λ` in these coordinates. Integrating the second equation from `ν=0` gives a holomorphic matrix `W(λ,ν,k)` in a polydisk about `(0,0,z₀)`. For `λ≠0` the residual of the first equation satisfies the homogeneous second equation by flatness and is zero at `ν=0`; hence it vanishes. Flatness extends across `λ=ν` by the identity theorem. The trace `tr Z=0` gives `det W=(-1)^(D−3)λ` throughout.

The analytic germs on the two boundary components are now restrictions of one matrix. For fixed physical `z` their limits as `k→z` are `W(0,0,z)` from both components. Off `k=z`, a nonzero-root frame has ordinary analytic dependence on `(t,z)`. This constructs a local frame with (70) at nearby interior branch points, (92) and (122), without inferring (122) by interchanging unproved limits. A common holomorphic invertible multiplier `M(k)` on the right preserves all three statements. Independent multipliers chosen on disconnected pieces need not preserve (122). Passing from a prescribed global normalization to this local frame requires comparison on both lifts.

**Two determinant obstructions to unlifted regularity (hand proof).** At fixed `k=z₀` real on an open rod and along `z=z₀`, (67) gives `λ=±ρ` exactly. With `f(k)≠0` the determinant (66) has a nonzero term linear in `ρ` and cannot be `C¹` in `t=ρ²` at this joint spectral/rod point. At fixed nonreal `k=z₀+iρ₀`, `ρ₀>0`, vary the physical radius at `z=z₀`: `λ=iρ₀±√(ρ²−ρ₀²)`. Its derivative from above is unbounded as `ρ↓ρ₀`. Multiplication by the nonzero constant `f(k)` gives the same obstruction to ordinary differentiability of the unlifted physical-variable determinant. The lifted chart resolves the square root there. The flat and Tangherlini determinants `2λ(k−a)` give exact examples for each obstruction. Both phenomena differ from the loss of Weyl differentiability at a *geometric* endpoint for *generic* `k`, proved below.

## The rod corner at generic spectral parameter

**Hand proof.** For an endpoint `c`, let `R=√(t+(z−c)²)`, `u=R+z−c`, `v=R−z+c`. Then `t=uv`, `z=c+(u−v)/2`. Suppose a common adapted frame gives `g=H diag(I,u,v)` with `H` continuously differentiable up to the two nonnegative coordinate axes and nonsingular there. The spectator identity block has size `D−4`; in four dimensions it is absent. The analytic version uses analytic `H`. For a smooth ordinary axis corner, the two degenerating columns have the indicated factors. The horizon-axis version uses the corotating generator and the axial generator. These are the respective Gram forms in Tod–Metzner–Mason, Theorem 3.8, (3.16)–(3.20), pp. 23–25, whose radial coordinates squared are our `v,u`. In the analytic rotation charts invariant scalars depend analytically on the two squared radii; for the boost factor the analogous invariant is the product of the two null coordinates. An analytic scalar vanishing on a coordinate axis is divisible by its defining coordinate. The determinants then give `det H=−1` for a unit-determinant adapted basis. The theorem gives the orders explicitly; using derivatives of the quotients requires regularity in those charts, in addition to boundedness of the quotients. [Tod, Metzner and Mason](https://arxiv.org/pdf/1303.0849)

Writing `D=λ²+uv`, the nonzero-root branch of (61) becomes

```
D ∂u Ψ = (uv g_u g⁻¹ − λv g_v g⁻¹) Ψ,
D ∂v Ψ = (λu g_u g⁻¹ + uv g_v g⁻¹) Ψ.
```

Indeed `u g_u g⁻¹=uH_uH⁻¹+H E_u H⁻¹` and there is the analogous formula for `v`. At `k≠c`, the root tending to `2(k−c)` is analytic in `(u,v)` and `D≠0` near the origin. Both connection coefficients are bounded and continuous up to the corner and analytic if `H` is analytic. Parallel transport along a short path joining points on the two incident boundary segments therefore tends to the identity as its length tends to zero in the quadrant. More explicitly the evolution differs from the identity by at most `exp(K·length)−1`, with `K` a uniform coefficient bound; approximation by interior paths and flatness identifies the two endpoint traces in a common Killing basis. This proves (104) with the stated geometric input. It says nothing about evaluating the transfer factor at its own pole `k=c`.

## Flat space and Tangherlini, including the obstruction

**Exact computation and hand proof.** For a real rod endpoint `a` write `p_a=a−z+√(t+(z−a)²)`, `q_a=a−z−√(t+(z−a)²)`, `P_a=p_a−λ`, `Q_a=q_a−λ`. These `P,Q` are scalar functions in this subsection, distinct from LT's transfer matrices. For either root `p`, at fixed endpoint `p_t=p/(p²+t)` and `p_z=−2p²/(p²+t)`. Direct substitution shows that `p−λ` is the scalar frame for `g=p`. Products, inverses and constant scalar multiples give the corresponding scalar frames for products, inverses and constant multiples of diagonal entries (choose that same constant on the frame). The useful identities are

```
P_a Q_a = 2λ(k−a),       (p_a−λ)(p_a−ν) = 2(a−k)p_a .
```

The second also holds with `p_a` replaced by `q_a`. Flat five-dimensional space centered at `a` has `g=diag(−1,p_a,−q_a)` and `Ψ=diag(−1,P_a,−Q_a)`. This is the unnormalized version of LT (194),(196), p. 35. The segment-dependent factors (197) are part of the comparison at infinity. With endpoints `a<b` the Schwarzschild–Tangherlini solution and a frame are

```
g = diag(−p_a/p_b, p_b, −q_a),     Ψ = diag(−P_a/P_b, P_b, −Q_a).
```

The Tangherlini metric is Pomeransky (13), p. 7. Both determinants of the displayed frames are `2λ(k−a)`. Both are rational in `λ`, which uniformizes the lifted spectral sphere at a fixed interior orbit point. The possible denominator zero `P_b=0` projects to `k=b`. In particular neither nonreal ramification point can be a pole. Off the endpoints, all physical coefficients `p_i,q_i` are analytic in `t,z` at the rod. For `k≠z` the plus trace is analytic there; the two sides agree at both geometric junctions for `k≠a,b`. The minus trace exists by reduction, even where direct substitution into a quotient produces `0/0`. For Tangherlini, the sheet-independent `B=Ψ(ν)ᵀg⁻¹Ψ(λ)` equals `diag(−(k−a)/(k−b),2(b−k),2(k−a))`. Substituting in (74) gives the same `k→z` limit on each open rod as the displayed plus frame. The script performs the three substitutions and the two endpoint matches as symbolic identities. [Pomeransky](https://arxiv.org/pdf/hep-th/0507250)

At `z=a` fix `k>a`, `k≠b`. The plus root is `λ=(k−a)+√((k−a)²+t)`. The third diagonal entry of Tangherlini's frame there is

```
−Q_a = √t + (k−a) + √((k−a)²+t).
```

Its derivative in `ρ=√t` at zero is one. A `C¹` function of `t` has derivative zero in `ρ` there. Every fundamental solution on a connected regular patch of this sheet differs on the right by an invertible matrix constant in the physical variables, for this fixed `k`. Its third row therefore has the same nonzero linear coefficient times a nonzero row. No choice of fundamental frame removes this obstruction. The argument applies throughout an interval of regular spectral values and to generic nonreal `k` by choosing the nonzero-root germ. There is no inference of a failure of (70), (104), (122) or of the boundary matrix identity.

## Rotating controls by finite dressing

**Hand proof from the published finite BZ transformation.** The following formulas specify actual matrices without expanding the determinants. For a diagonal seed `S(λ)`, its metric `g₀=S(0)`, distinct real pole trajectories `d_i`, and row vectors `m_i`, put the rows into `M`, and define

```
Γᵢⱼ = (M g₀ Mᵀ)ᵢⱼ / (t+dᵢdⱼ),
N = g₀ Mᵀ diag(1/dᵢ) Γ⁻¹,
D(λ) = [I + N diag(1/(λ−dᵢ)) M] S(λ).
```

This is Pomeransky (8)–(11), pp. 5–6. When `m_i=c_i S(d_i)⁻¹` (with the nonzero projective limit when needed), `D` solves the BZ pair for the dressed metric `D(0)`. Multiplication by a scalar seed frame for a scalar multiplier of the metric preserves the equations. A constant Killing change `g↦AᵀgA` is implemented by `Ψ↦AᵀΨA`. These statements follow by direct differentiation for scalar and constant factors. [Pomeransky](https://arxiv.org/pdf/hep-th/0507250)

* **Kerr.** Set the positive Weyl half-length to one by choice of units. Use `z=xy`, `t=(x²−1)(1−y²)`, `x>1`, `−1<y<1`. Let `a=−1,b=1` for pole locations, so `p_a=(x−1)(1−y)`, `p_b=(x+1)(1−y)`, `q_a=−(x+1)(1+y)`. Take `S=diag(−1,t−2zλ−λ²)`, trajectories `(q_a,p_b)` and rows `(1,s/q_a)`, `(1,−s/p_b)`, `−1<s<1`. They come from constant polarizations since `t−2z d_i−d_i²=−2a_i d_i`. Multiply `D` by `(p_b−λ)/(p_a−λ)`. Set the physical mass `m=(1+s²)/(1−s²)`, spin parameter `a_K=−2s/(1−s²)`, and transform with `A=[[1,−2a_K],[0,1]]`. Direct symbolic computation of all three entries at `λ=0` gives Boyer–Lindquist Kerr with `r=x+m`, `cosθ=y`, `m²−a_K²=1`. Positive length rescaling restores the second dimensional parameter. The script verifies (104) at **both** ends and (122) on **each** entire open rod, including both spin signs. The classical two-real-pole construction is given by [Belinski and Zakharov, §3](https://zakharov.itp.ac.ru/pub/data/1979/1979-04-e_050_01_0001.pdf).
* **Myers–Perry.** Now take `a=−α,b=α`, `α>0`. Use `S=diag(1,λ−q_a,p_b−λ)`, trajectories `(p_a,q_b)` and rows `(T₊,0,Ψ₊/(p_b−p_a))`, `(T₋,Φ₋p_bp_a/[t(p_b−p_a)],0)`. Multiply `D` by `−(p_a−λ)/(p_b−λ)` to reverse the background rescaling in (14)–(16). Apply the constant Killing change in (20), with an overall time orientation chosen for the signs of the physical angular momenta. Choose the projective row scales so `(Ψ₊Φ₋)²−16α²(T₊T₋)²=1`, as required just before (19). This makes the constant Killing change unimodular up to time orientation. The parametrization (19), the regular metric (21)–(22), and the nonvanishing determinant ratio (23) give the physical exterior. In addition to the exact family construction, the script takes `α=1`, `(T₊,T₋,Ψ₊,Φ₋)=(1/2,2/3,1,5/3)` and checks every metric component in (21) for symbolic `x,y`. For this doubly spinning member it checks both corner matches and all three open-rod sheet matches as identities in the rod coordinate. [Pomeransky, pp. 7–10](https://arxiv.org/pdf/hep-th/0507250)
* **Balanced Pomeransky–Sen'kov.** Write `p_i=p_{z_i}`, `A_i=p_i−λ`, `B₄=t/p₄+λ`. Use `S=diag(A₁A₃/(A₄B₄),−A₁A₂/B₄,−A₂A₃/A₄)` and `d_i=p_i`, `i=1,2,3`. Take the projective limits of `(λ−p_i)c_i S(λ)⁻¹` at `p_i`, with `c₁=(C₁,1,0)`, `c₂=(0,C₂,1)`, `c₃=(1,0,C₃)`. Apply the common Killing change (2.12), with the optional time reversal preceding (3.1). The constants, physical rod origins and phantom position are (2.6), (2.10)–(2.11), (2.15), (2.17)–(2.18); balancing sets the metric parameter to `2μ/(1+μ²)` by (4.6). Equation (2.5) relates `det Γ` to the conformal factor, and Appendix B.1, (B.1)–(B.4), gives the explicit identification with the balanced ring. The script also checks one genuinely two-spin balanced case at `(μ,ν)=(1/3,1/12)`, `(x,y)=(5/6,−5/3)`. It verifies the exact pole locations, polarizations, determinant, `g_tt` against (3.1)–(3.4), both equations (61) using exact rational derivatives at `λ=3` and `λ=−t/3`, the determinant of each frame, and sheet bilinear symmetry. This point calculation is independent of the local transport lemmas. [Chen, Hong and Teo, pp. 5–11, 15 and Appendix B](https://arxiv.org/pdf/1108.1849)

For each finite dressing, fix an interior point where the displayed inverses exist. `D` is rational on the entire `λ` sphere. Its possible spectral poles project to its real dressing or seed origins (and possibly infinity). At a nonreal ramification point `λ=±iρ` the two values coincide and no real pole is encountered. The unreduced seed and real-pole multiplier in Kerr may have determinant zeros at additional real spectral values (for example the Minkowski seed factor `−2kλ`). Fundamental-frame and inverse identities are asserted at generic `k`; finite-dimensional gauge choices can change these exceptional values. Vanishing apparent divisors in the physical variables can be crossed by parallel continuation wherever the metric is regular. For Myers–Perry and the ring, the cited conformal-factor ratios also control `Γ` on the interior where the respective raw seed is regular.

Off the dressing origins the radicals `√(t+(z−z_i)²)` are analytic in `(t,z)` near each open rod. The dressed matrix is meromorphic after substituting `t=−λν`, `z=k−(λ+ν)/2` into it. On a regular complexified interior patch it differs from the local holomorphic nodal frame by a multiplier depending only on `k`. The identity theorem extends that equality as a meromorphic identity to the connected local nodal polydisk. Away from exceptional spectral values it therefore has the two equal limits in (122). At a geometric corner the nonzero root and the corner connection above give (104). The interior point calculation does not supply a spatial infinity estimate.

**Exact determinants (hand proof).** If `D₀=diag(dᵢ)` denotes the pole matrix and `χ` the dressing multiplier, the defining relation is `M g₀ Mᵀ=tΓ+D₀ΓD₀`. Sylvester's determinant identity gives

```
det χ(λ) = det[(λI−D₀)Γ + M g₀ Mᵀ D₀⁻¹] / [det(λI−D₀) det Γ]
         = det(λI+tD₀⁻¹)/det(λI−D₀).
```

Including the scalar background multiplier and normalized Killing change yields `det Ψ_MP=2λ(k−a)²/(k−b)` and `det Ψ_ring=2λ(k−z₁)(k−z₂)(k−z₃)/(k−z₄)²`. These expressions are generic meromorphic identities, also valid after continuation. At the phantom value `k=z₁` the ring raw frame loses rank; the next calculation shows that its *entries* are regular there.

**Sharp ring denominators and sheet matching (hand proof).** In the raw balanced-ring transformation, `m₁` has support `(1,2)`, `m₂` has support `(2,3)` and `m₃` has support `(1,3)`, counting columns from one. On precisely those columns `S(λ)` contains `p_i−λ`. Thus every row `m_i S(λ)/(λ−p_i)` cancels its putative dressing pole before summing. The only possible spectral poles in the entries are the seed roots `p₄,q₄`, both simple for `t>0`. Put `d(k)=k−z₄`. At fixed interior orbit point the raw frame has a cubic-or-lower polynomial numerator `C(λ)` over `(λ−p₄)(λ−q₄)=2λd(k)`, since it grows at most linearly at large `λ`. Write its four matrix coefficients as `C₀,…,C₃`. Then

```
d(k) Ψ = A(k) + λ B(k),
2 A(k) = C₁+t C₃−2(k−z)C₀/t,
2 B(k) = C₂+C₀/t+2(k−z)C₃ .
```

In particular **both coefficient matrices are affine in `k`**. At any open rod, take two fixed generic nonreal `k` with both roots distinct at the boundary. The plus traces extend there via the regular rod connection; the minus traces extend via `g Ψplus⁻ᵀ B_involution`. The latter matrix is independent of position by (73); the displayed raw determinant is nonzero at these chosen nonreal values and nonzero plus roots. Solving the two pairs of equations for the two affine polynomials gives finite boundary coefficient functions. At an analytic open rod the same argument gives analytic coefficient functions in `(t,z)`. Thus *every* open rod, including at the physical phantom, has both limits (122) equal to `A(z)/(z−z₄)`. This argument works for the full regular finite-dressing family wherever the prescribed constants and the seed formula are defined. The rank loss at a spectral dressing origin is a separate issue for the inverse matrix. At `k=z₄` LT do not need (122) at that geometric endpoint.

**Independent exact arithmetic for the ring.** For the two-spin sample above, the second script evaluates both exact rod traces at two rational spectral parameters to reconstruct both affine coefficient matrices, then checks them with a third parameter. It works at six physical points: both sides of the phantom on the first open rod, *at* the phantom itself, and one point on each of the other three rods. It verifies that `k→z` on both traces and that the direct interior approaches `k=z`, `λ=±ρ` give the same finite matrix. At `k=2` three interior rays give identical limits at each geometric endpoint and the phantom. These path checks supplement the general corner proof; finite sampling of angles alone would not establish (104). Every extracted leading series coefficient lies below the computed precision and has exact rational arithmetic. The Kerr, Tangherlini and Myers–Perry rod checks separately verify finiteness of each individual trace before comparing them.

**Reproduction.** Run `uv run python scripts/check_bz_frames.py` and `uv run python scripts/check_bz_ring_limits.py` from the repository root. The checks use exact rational functions, limits and rational first derivatives. No floating-point tolerances enter. For a prolate rod the plus substitution uses the regular value `λ=2(k−z)`, and the minus substitution first retains `h=λ/t` as an independent variable, specializing it to `−1/[2(k−z)]` after the rod limit. All checks compare finite expressions after cancellation.
