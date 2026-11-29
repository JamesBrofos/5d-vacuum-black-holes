# Left-normalized spectral gauges for Myers–Perry and the balanced ring

**Hand proofs and exact computations.** For the raw finite dressings `F` specified in the [regularity note](bz-regularity.md), the normalization is `Ψ=F M_L(k)⁻¹`. We give a closed matrix for the entire nondegenerate Myers–Perry family and a finite rational formula for the entire balanced Chen–Hong–Teo ring family. The formula includes the integration constant of the left Ernst potential. Independently computed sample results for the ring are stated separately. Throughout `t=ρ²`, `p_i=z_i−z+√(t+(z−z_i)²)`, `q_i=−t/p_i` and `λ=μ`. Time orientation and angular handedness must be used consistently on the metric and the frame.

## Extracting the prescribed normalization

**Hand proof.** Order the standard basis so that the third Killing field collapses on the left exterior. The plus trace on that open rod satisfies

```
F_L(z,k) = X_L(z,k) M_L(k),          X_L = [−I₂   b_L(z)]
                                                  [  0   2(k−z)].
```

Fix the physical primitive so that `b_L(z)→0` as `z→−∞`. Then the following *entrywise* limit gives the whole right multiplier, including the two upper shear constants:

```
M_L(k) = lim_{z→−∞} diag(−1,−1,1/[2(k−z)]) F_L(z,k).                    (1)
```

Indeed the prefactor times `X_L` is the identity with its upper-right column shifted by `−b_L(z)`. At an arbitrary finite anchor that term generally survives. For the right exterior the corresponding prefactor is `diag(−1,1/[2(k−z)],−1)` and the limit is `z→+∞`. Equation (1) only uses integration on the open axis and the physical exterior potential normalization; no estimate for an oblique BZ path is required. [LT (93)–(100), (110)–(112), (203)–(204)](https://arxiv.org/pdf/2008.12761v2)

## Myers–Perry in elementary rational form

**Hand proof and symbolic computation.** Set the Weyl half-length `α=1`. Use `x>1`, `−1<y<1`, `z=xy`, `t=(x²−1)(1−y²)` and endpoints `a=−1`, `b=1`. Let `r,s` be real, `Δ=1−r²s²>0`, `c=Δ⁻¹ᐟ²`. The normalized Pomeransky constants are `Ψ₊=1, Φ₋=c, T₊=r/2, T₋=sc/2`. The physical spin parameters are `a₁=2sc`, `a₂=2rc`, and the mass parameter is `ρ₀²=4(1+r²)(1+s²)/Δ`. These give every positive-mass nondegenerate hole after restoring the scale. For fixed `α>0` and real physical spin lengths, choose the root `0<d≤1` of `d+[a₁²a₂²/(16α²)]d²=1` and take `r=a₂√d/(2√α)`, `s=a₁√d/(2√α)`. Pomeransky's positive, subextreme branch of (19) then fixes the mass. This includes zero and either sign for each spin. For `α≠1` divide `z,ρ,k,λ` by `α` and spin lengths by `√α`. To transport a left-normalized frame to physical units multiply on the left by `diag(1,√α,√α)` and on the right by `diag(1,1/√α,√α)`; the metric rescales by congruence with the left matrix. [Pomeransky (17)–(23), pp. 7–10](https://arxiv.org/pdf/hep-th/0507250)

Choose the constant Killing change `A=HD`, where

```
H = [−1    2s     2r]     D=diag(1,c,c).
    [ 0     1    −rs]
    [ 0    −rs    1 ]
```

The first sign is the time orientation used for the metric control. Set `J=1+2r²+r²s²`, `V=(1+r²)(1+s²)`, `f=(kΔ+J)/[(k−1)Δ]`, `b=−4crV/[(k−1)Δ]`. Then the raw physical frame in the regularity note has

```
M_L(k) = [  f              0                 b          ]
         [ −2cs f         2(k+1)            −2cs b      ]
         [  cr/(k−1)       0         c²(kΔ−J)/(k−1)     ].                (2)
```

Here `det M_L=2(k+1)²/(k−1)` agrees with the raw determinant divided by `λ`. To derive (2), rescale the two projective rows of the raw dressing to `(r(1−y),0,1)` and `(s(1+y),1,0)`. With `W=(x−1)Δ+2+r²(1−y)+s²(1+y)>0`, the matrix `N` of the regularity note becomes

```
            [r    −s ] [ (x+1+s²(1+y))(x+y)    −rs(x²−y²)              ]
2/[(x+1)W]  [0  −x−1] [ −rs(x²−y²)              (x+1+r²(1−y))(x−y)  ].
            [x+1  0 ]
```

This follows by inversion of the two-by-two `Γ`. Take `y=−1`, substitute `λ=2(k+x)`, and apply (1) with `z=−x`. This gives (2) by taking the leading powers in `x`. The script does the same on `y=+1` for the right exterior.

**Exact all-parameter checks.** With `r,s,x,y,λ` indeterminate the program verifies `det Ψ=λ` and that `(λ−q_a)(λ−q_b) Ψ` is polynomial in `λ` of degree at most three with nonzero physical denominators dividing `WΔ²`, up to the displayed constant basis factors. Its cubic coefficient is `E₃₃`. Every two-by-two minor of each possible residue vanishes. All three rod matches and both endpoint matches are tested in the same symbolic frame, with separate checks of finiteness before comparison. The pairing `F(ν)ᵀg⁻¹F(λ)=M_Rᵀ diag(−1,1,−1)M_L` is checked for both spin parameters and the full spectrum at `x=3,y=0`; (73) makes it constant in physical position. These are finite algebraic identities, with one physical point used only for the position-independent bilinear. [Exact Myers–Perry control](../scripts/check_bz_canonical_mp.py)

## A finite rational gauge for every balanced ring

**Hand proof.** Take `0≤ν<μ<1`, `κ>0` in Chen–Hong–Teo (CHT), (2.14)–(2.18), (3.5), and set their metric `λ_CHT=2μ/(1+μ²)`. Use the four origins and real polarizations of the regularity note. At `ν=0`, use the continuous balanced formulas: on this branch `α_CHT=1`, `β_CHT=ν(1−μ²)/[μ(1−ν²)]`, and after canceling in (2.11),

```
z₁ = κ² (μ−ν)(3μν−μ+ν−3)/[(μ−1)(ν+1)(μν−1)].
```

In the full range set χ=(μ−ν)/(1−μν)∈(0,1). Then z₁=−κ²χ(3+χ)/(1−χ)<−κ²χ, and the squared basis normalization ζ²=κ⁴(1+μ)²(μ−ν)²/[μ²(1+ν)²] is strictly positive. In particular `ν=0` still has four distinct seed origins, and `C₂=C₃=0`, `C₁≠0`. Reflections of either physical angular coordinate conjugate the metric and transform the frame by the same constant basis change. For the reversed rod order use `z'=−z`, `k'=−k`, `λ'=−λ` and switch the two angular slots by the permutation matrix `P`. Direct substitution preserves (61). The old right nonzero trace is the new left one; its bottom factor `2(k−z)` changes sign. For the reflected raw frame `Pᵀ F P` the new left gauge is `diag(1,1,−1) Pᵀ M_R(−k') P`, which also changes the sign of the corresponding potential column and preserves its zero limit at the new left infinity. [CHT (2.6)–(2.18), (4.6), Appendix B.1–2](https://arxiv.org/pdf/1108.1849)

The following formula specifies `M_L(k)` entirely in terms of the input parameters. It involves one derivative of rational expressions and a leading coefficient of a rational function in one variable. There is no integration, fitted branch data or unknown `b_L` in it.

1. Use an indeterminate `z<z₁` on the left rod and an arbitrary generic spectral sample `s`. Work to first order in `t`, putting `p_i=2(z_i−z)+t/[2(z_i−z)]` and `λ=2(s−z)+t/[2(s−z)]`. Use `S` and `M` of the CHT dressing in the regularity note. Thus `M` consists of the three projective residue rows with no time derivatives. Define `K=t g₀=diag(p₁p₃,−p₁p₂p₄,−t p₂p₃/p₄)` and `G_ij=(M K Mᵀ)_ij/(t+p_i p_j)`, with `i,j=1,2,3`.
2. In the original basis write

```
D = det G,
P = [D I + K Mᵀ diag(1/p_i) adj(G) diag(1/(λ−p_i)) M] S(λ).
```

The raw frame is `P/D`. For generic `s` all factors displayed are analytic in `t` up to this open left axis. Apply the constant congruence `P↦AᵀPA` of CHT (2.12), including the selected time orientation.
3. Compute the rational matrix

```
T(z,s) = (∂t P)|₀ / (∂t D)|₀ .
```

The derivative denominator is nonzero as a rational function of `z`. Indeed with trivial polarizations the three rows lie in distinct seed coordinate directions, two diagonal entries of `G` have finite nonzero limits and the third vanishes simply. The projective row rescalings can be taken identical for the dressed and trivial data. By CHT (2.5) the ratio of the two `Γ` determinants is proportional to the ratio of their conformal factors, finite and nonzero on a sufficiently far open left axis. The extra common factor in `G=tΓ` cancels from the ratio. Thus `D` has a simple zero for generic such `z`. The bounded plus trace implies `P|₀=0`; equivalently this follows by using the null vector of `G|₀` in the numerator. Therefore `T` equals the actual one-sided plus trace. CHT (2.2b) gives the nonzero seed limit, and the regular asymptotic exterior has `e^{2ν}>0` there. [CHT, pp. 5–7](https://arxiv.org/pdf/1108.1849)
4. Let `R(s)` be the coefficient of `h⁰` in `diag(−1,−1,h/[2(1+hs)]) T(−1/h,s)`. This is an ordinary rational leading-coefficient operation. Equation (1) fixes the additive potential gauge. Choose three distinct generic spectral values `s_j` and write `L_j(k)=∏_{i≠j}(k−s_i)/(s_j−s_i)`. Then the answer for arbitrary `k` is

```
M_L(k) = [Σ_j L_j(k) (s_j−z₄) R(s_j)] / (k−z₄),     Ψ=F M_L⁻¹.        (3)
```

For the degree bound, the regularity note proves `(k−z₄)F=A(k;t,z)+λB(k;t,z)` with both polynomials affine and finite at an open rod. On `z<z₁` its plus trace has quadratic-or-lower numerator. At a fixed ordinary left anchor its last row vanishes at `k=z`, by the open-rod matching and the vanishing last row of the physical Gram matrix in (74) (choose a generic anchor where the reduction matrices are regular). Thus the last row is divisible by `k−z` after multiplication by `k−z₄`. Multiplying by `X_L⁻¹` introduces no other denominator. This proves the interpolation bound for (3). It also follows by taking the far-left limit of the plus numerator coefficients at three fixed regular spectral values, since the last-row normalization has a nonzero limit after multiplying through by `h`. A fourth spectral value gives an independent check.

## Consequences for the entire ring family

**Hand proof.** The raw determinant identity gives `det M_L=2∏_{i=1}^3(k−z_i)/(k−z₄)²`, hence `det Ψ=λ`. For `k` away from the four seed origins the right gauge is holomorphic and invertible. All physical junction matches and all open-rod spectral-node matches at such `k` are preserved. At the phantom, `k=z₁`, the raw and the inverse gauge can separately lose rank or have a pole. There the physical metric is analytic on an open rod. The affine coefficients of the raw frame are analytic in `(t,z)` there, by interpolation of generic regular plus and minus frames, as in the regularity note. The raw frame therefore extends holomorphically in `(λ,ν,k)` through that nodal chart since `k−z₄≠0`. Its boundary data equal `X_L M_L`. Uniqueness against the local node frame shows that `F M_L⁻¹` continues as that *same* regular frame on both lifts. At real `k=z₁` one can transport each of the two resulting germs into the whole interior without meeting a physical branch point. This removes the phantom in the normalized frame, including at its own physical open-rod point. The argument proves (122) along every physical open rod. Divisors at actual rod origins still require the usual meromorphic interpretation.

The all-parameter physical checks give the independent right-exterior frame and its native rod factors as well. For the ring they verify divisibility and both divided last rows at the removable seed location directly on the measured Gram. [Myers–Perry](mp-real-transport-inputs.md) · [Balanced ring](ring-real-transport-inputs.md)

## Independent balanced-ring calculation

**Exact computation.** For `μ=1/3, ν=1/12, κ²=15925/42592` with CHT (2.12) and positive `C_i`, set `d=42592k−15925`. Direct (3) gives

```
          [ 42592k+31395               1135680/121                             283920/11                 ]
d M_L =   [ 6(170368k+919945)/121      (19954863104k²−8286103232k+2398121895)/234256  −3(10136896k−16625635)/1331 ]
          [ −11616                    −5736                                  42592k−11679              ].
```

The script calculates this exterior matrix from the axis and independently from two oblique rays in the left sector, using LT's flat comparison (198). It calculates `M_R` along two rays in the right sector. It keeps a fourth spectral value out of each degree-two reconstruction. At the same interior test point as the regularity note, it verifies, as identities in the whole spectral variable, the exact determinant, three nonzero simple rank-one residues over the physical endpoints, both regular phantom lifts, rank two at `λ=0` and the leading coefficient `E₃₃` at `λ=∞`. It also verifies `F(ν)ᵀ g⁻¹F(λ)=M_Rᵀ diag(−1,1,−1) M_L` there, confirming the pairing obtained at *spatial* infinity. The same checks pass at the singly spinning edge with `μ=1/3, ν=0, κ²=9/32`, `z_i=(−15,−3,3,9)/32`, `(C₁,C₂,C₃)=(1,0,0)`. Its independent physical test point is `(t,z)=(35/324,−11/288)`. The oblique-ray and exact nonzero-residue computations are controls on these two samples; the hand proofs above supply the parameter-quantified statements. [Exact ring control](../scripts/check_bz_canonical_ring.py)
