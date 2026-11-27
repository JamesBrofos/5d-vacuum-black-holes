# The length-normalized balance for n = 2, 3 and 10

We measure the dimensionless quantity ρ = C/[λ_D(λ_H + λ_D)] on the unbalanced moduli space of (25)–(28), imposing the six finite-endpoint signs (19)–(20). The balance polynomial C is (37). To keep the numerical equations scaled over short and long finite rods, set d = λ_D, i = 1/(1+d), s = d/(1+d), x = (1+d)(ω₁ − n f₀ᴰ), y = ω₂ − f₀ᴰ, p = f₀ᴰ/s and q = f₁ᴰ/(d s). The unknowns in each numerical solve are (x,y,p,q), with (n,d,j₁,j₂) fixed.

## Spin grid and the near-extremal boundary

The scan used λ_D = 0.002, 0.02, 0.1, 0.3, 0.7, 1.5, 4, 12, 40, 150 and 1000. For each length we started from the known static solution, followed neighboring accepted roots across 0 ≤ j₁ ≤ 1.5 and −1 ≤ j₂ ≤ 1 at spacing 0.02, and accepted at most one root per grid point. We required λ_H and all six signed residues to exceed 10⁻⁸, and a maximum absolute residual below 2 × 10⁻¹⁰ in the scaled equations. The script checks symbolically that these four residuals equal (26)–(27) divided, respectively, by 1, 1, d and d².

| n | Accepted grid roots | Smallest grid ρ | (j₁, j₂, λ_D) |
|---|---:|---:|---|
| 2 | 26,957 | 2.66799904879 | (1.22, 0, 1000) |
| 3 | 27,191 | 3.75187401864 | (1.14, 0, 1000) |
| 10 | 27,786 | 10.9145436854 | (1.04, 0, 1000) |

A second scan fixed λ_H = 10⁻⁵ on the same eleven rods. For each rod we started on the first singly spinning family (53)–(62), then solved for the two spins and x,p,q as y moved from zero in either direction. Each direction used 400 logarithmically spaced magnitudes 10⁻⁹ ≤ |y| ≤ 12. Continuation stopped at the first failed solve or failed sign check. The threshold on signed residues here was zero, so individual double-precision signs very near a boundary may be sensitive to round-off.

| n | Accepted boundary samples | Smallest boundary ρ | Approximate (j₁, j₂, λ_D) |
|---|---:|---:|---|
| 2 | 6,037 | 2.66799904298 | (1.2242805, −2.68 × 10⁻⁶, 1000) |
| 3 | 6,011 | 3.75187400109 | (1.1544067, −2.04 × 10⁻⁶, 1000) |
| 10 | 4,024 | 10.9145436762 | (1.0487251, −1.62 × 10⁻⁹, 1000) |

## Short and long finite rods at high precision

At 160 decimal digits we solved (26)–(27) on two different approaches to λ_H = 0 with both spins nonzero. For d = 10⁻⁸ and 10⁻²⁴ we fixed λ_H to its value on the j₁ = 1, j₂ = 0 family at that d and set y = 0.001d. For d = 10⁸ and 10²⁴ we set λ_H = 1/d and y = 0.001. We checked the positive lengths and six signed residues in the original variables and obtained maximum scaled residual below 10⁻⁹⁵. The checks use floating-point arithmetic throughout.

| n | ρ at d = 10⁻⁸ | ρ at d = 10⁻²⁴ | ρ at d = 10⁸ | ρ at d = 10²⁴ |
|---|---:|---:|---:|---:|
| 2 | 15001.875055 | 1.500000000002 × 10¹² | 2.666666680000 | 2.666666666666666666666668 |
| 3 | 26668.333463 | 2.666666666668 × 10¹² | 3.750000018750 | 3.750000000000000000000001875 |
| 10 | 99001.515496 | 9.900000000002 × 10¹² | 10.909090963636 | 10.90909090909090909090909636 |

At d = 10²⁴ the triples (j₁,j₂,λ_H) are approximately (1.22474487139, 6.667 × 10⁻²⁸, 10⁻²⁴), (1.15470053838, 7.500 × 10⁻²⁸, 10⁻²⁴) and (1.04880884817, 9.091 × 10⁻²⁸, 10⁻²⁴) in table order.

## Grid estimates and the missed branch

The spin grid and its continuations initially suggested inf ρ = 8/3, 15/4 and 120/11 for n = 2, 3 and 10. These are the sharp constants on the chart with 1−ω₁(ω₁−n f₀ᴰ) ≠ 0. There is an exact upper bound on each infimum from the known static family. Its residues (45)–(46) and the definition of C in (37) give ρ = t+1−t/(t+n²). Equation (42) gives λ_D = (t+n²)/(t²−n²). Taking t ↓ n on the admissible static branch sends λ_D → ∞ and gives exactly the three values above. The script checks these substitutions and limits with rational arithmetic at each of the three n. The numerical searches track branches connected to the seeds. A separate exact reconstruction found an exceptional branch at 1−ω₁(ω₁−n f₀ᴰ) = 0. At n = 3 and 10 that branch contains points passing all six endpoint signs with ρ arbitrarily close to 2 from above. At n = 2 it fails the upper horizon sign. The sharp constants on the full endpoint-admissible set are therefore 8/3, 2 and 2. At a distance of 10⁻²⁴ from the limiting parameter the exceptional samples have ρ−2 approximately 2.41162393 × 10⁻²³ and 2.48738462 × 10⁻²² for n = 3 and 10. [Generic lower bound](all-rods.md), [exceptional reconstruction and samples](exceptions-nonzero.md).

For the n = 0 control, the same exact balance and six-residue filter accepts the balanced ring with λ_D = 9/7, j₁ = 8/7, ω₁ = 1/2 and the remaining parameters zero. Its ρ is exactly zero.

Reproduce from the study directory with `uv run python scripts/scan_length_ratio.py`, then repeat with `--boundary` and `--corners`.
