# Five-rod two-spin study · 28 November 2026

**Run in progress.** The run started at 12:05:01 UTC and is scheduled to end at 22:05:01 UTC. Branch `two-spin-2026-11-28` starts at `b373bc4`. The launch commit `bcb9e0d` adds the brief and independent matrix checker.

**Starting point.** Joint balance with two unrestricted spins is open at every winding. At winding one the complementary relative gap has infimum zero on either balance surface. At winding zero the same is known on the inner surface. Both statements allow two nonzero spins. They concern limiting cone-angle matching at extremality. The complementary raw gap stays strictly positive on the certified approaches. [Previous report](REPORT-2026-11-28.md)

| Winding | −3 | −2 | −1 | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Previous numerical minimum of `abs(b_ER)` on inner balance | .896271 | .824681 | .648456 | .040558 | .023740 | .671629 | .826424 | .900069 |

The previous survey reached outer balance only at winding one, with smallest sampled `abs(b_DE)` of .020745. Other windings have no sample in this table. [Surface data and coverage](notes/five-rod-surface-map.md)

**Current work.** A tests the joint discriminant and lower gauge on lens data starting at winding two. B studies the extremal neighborhood and the winding-zero and winding-one interiors. C ports the all-winding singly spinning obstruction to Lean. [Run brief](briefs/2026-11-28-two-spin.md)

**C · Exact computation, independently reviewed.** An explicit winding-two point in ℚ(√55) satisfies both corner balances and every matrix hypothesis of the winding-one theorem with winding replaced by two. It violates the lower D and left axis signs and full spectral symmetry. The requested all-integer implication with those exact hypotheses is false. The matrix bridge for a corrected theorem retains the lower D sign at winding two and above. [Counterexample and bridge](notes/five-rod-all-winding-matrices.md)

**A · Exact computation and limiting argument, independently reviewed.** On compact positive length triples at any lens winding, the larger relative gap stays bounded away from zero when j₂ω₁, j₂ω₂ and j₂f₀ᴸ are sufficiently small. The first time skew signs both pressure corrections, and the lower D gauge controls the sign of the spatial jump combination. [Small-spin theorem](notes/five-rod-small-second-spin.md) · [Time skew](notes/five-rod-time-pressure.md)
