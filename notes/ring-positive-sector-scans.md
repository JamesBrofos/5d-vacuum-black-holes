# Seeking signed rings in the positive first-jump strip

Two native continuation searches targeted the still-open winding sectors before their analytic exclusions were established. Each stage minimized a first-jump target and weighted relative corner gaps on the square native gauge system. The finite rod lengths, normalized horizon length and spin ratio varied continuously within each prescribed chart. The integer rod directions were fixed. Each new real evaluation checked the signed endpoint discovery rule; accepted steps passed all open-rod sign checks. As each layout received a complete hand exclusion, the search on it was stopped and the next layout prioritized. The counts below cover completed and saved stages. [Search driver](../scripts/ring_split_jump_sector_search.py) · [Six-rod exclusion](ring-split-six-classification.md) · [Two-plus-two exclusion](ring-smaller-doubleton-classification.md)

| Layout | Completed stages | Guarded evaluations | In targeted strip at last point | Best terminal maximum gap, all stages | Best terminal maximum gap inside strip |
| --- | ---: | ---: | ---: | ---: | ---: |
| Six-rod split | 10 | 45,534 | 7 | 0.601693 | 0.636782 |
| Seven-rod two-plus-two | 16 | 64,471 | 2 | 0.396080 | 0.872745 |

All 26 completed stages reached their cap of 65 iterations. These are minima among terminal points, not every intermediate step. At winding three, the target strip was \(1<z<2\), with target readings 1.12 and 1.64. The six-rod search visited both signs of the projected spin offset. At winding two the two-plus-two search targeted \(z<-1\); none of the twelve completed stages attained that inequality. Its four remaining stages used winding three and the minus turn on the negative-offset sheet. For six rods the best point inside the strip had \(z=1.044768440,\ h=0.0000999\). At two-plus-two it had \(z=1.119147411,\ h=0.00011003831\). Neither scan triggered the discovery rule. [Six-rod endpoints](../data/ring-split-jump-sector-six.json) · [Two-plus-two endpoints](../data/ring-split-jump-sector-two.json)

For the closest overall and in-strip endpoints on each layout, an independent original-matrix calculation checked the rational decimal input and every open-rod determinant. An interval Newton enclosure verified a unique nearby lower-gauge root, the signed endpoints and a nonzero gap at every ordinary junction. Both balanced four-rod families are controls for the hand exclusion and its native signs. [Reproduction and interval replay](../scripts/ring_jump_sector_controls.py) · [Two-spin balanced control](../lean/BlackLens/TwoSpinRingWitness.lean)

Independent review reproduced the terminal counts, winding and projection-sign coverage, and the four rational and interval controls.
