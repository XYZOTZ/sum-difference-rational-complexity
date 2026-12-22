# Lean supplement: How the sum-difference gap depends on the number of slopes

**Released 22 December 2026 as a source-only verification supplement.** This source-only package does not change the original dated preprint. The new mathematics, proof, formalization and writing are AI-generated; the human initiator supplied resources and authorized the research. No human mathematical originality, understanding, independent verification, or peer review is claimed. Earlier cited mathematics and upstream libraries retain their respective authorship and licenses.

## What is formalized

The original finite joint laws, finite set and entropy exponents, rational complexity, Theorems A and B, Lemmas C–E, genuine conditional-copy constructions, and the rational worst-case family are represented by actual definitions rather than assumed versions of their conclusions. The central claims have strict compilation, named-axiom audit and target kernel replay receipts. The 85 exact proof sources also passed an isolated umbrella import in a package requiring only the matched Mathlib lock, and all 17 central/auxiliary declarations printed only the three standard axioms (evidence/isolated-final-audit.log). This isolated import used previously built verified objects; it was not a from-scratch rebuild. **Integrated whole-dependency fresh replay passed on 22 December 2026 at 14:12:27 UTC.** The initial source asset recorded pending status at its publication time; this dated update confirms all 85 exact source objects in the successful integrated entry. This is not a claim of a separate standalone fresh replay. The strict builds and target kernel replays of the mathematical modules, and the isolated umbrella import and 17 named-axiom checks, have passed. No whole-dependency fresh result is implied by these checks. See FRESH-STATUS.md for updates.

| Paper | Main declarations |
|---|---|
| (1), actual minimum | `DotLean.SlopeA.both_least` |
| (2) complexity | `DotComb.Slopes.ratio_iff` and `DotLean.SlopeA.complexity` |
| (3), both bounds | `DotComb.Slopes.theoremA` |
| (4), B | `SlopesFinite.Polynomial.theoremB` |
| (5) C | `SlopesFinite.Polynomial.lemmaC` |
| (6) D | `SlopesFinite.State.lemmaD` |
| (11) E | `SlopesFinite.lemmaE` |
| (14), (15) | `SlopesFinite.Clone.eq14`, `SlopesFinite.Clone.eq15` |
| (16) | `DotComb.Slopes.box_double` |
| (17) | `DotComb.Worst.eq17_entropy`, `DotComb.Worst.eq17_cardinality`, `DotComb.Worst.sharp_order` |

The last statements quantify over all admissible rational configurations of exact complexity D for each k,D≥1. The infimum is bounded between 1/[5+360(k+1)D] and 2/(kD+1), hence between 1/(725 kD) and 2/(kD). This is a worst-case infimum, not an upper bound valid for every configuration. `SlopesFinite.Worst.family_certificate` establishes actual exact complexity and separation for the family. The earlier partial assumptions are not part of these final statements.

## Reproduction

Lean 4.32.0, mathlib revision 81a5d257c8e410db227a6665ed08f64fea08e997. The dependency lock includes only mathlib and its matched transitive dependencies. Use the pinned `lean-toolchain` and `lake-manifest.json` without updating them. If dependencies and their caches have not yet been obtained, run `lake exe cache get` in this directory. Then run `bash verify.sh` in a supported Lean/Linux environment. This script compiles every source module in topological order with warnings treated as errors, prints the central named axioms, and performs whole-dependency kernel replay. It performs no native-decide substitutions or untrusted calculation shortcuts. Verify that the only reported axioms are propext, Classical.choice and Quot.sound.

`MODULES.csv` records the SHA-256 of every frozen proof source. The original preprint and its December 17 timestamp remain separate from this December 22 formalization.

### Additional scope/observations

`SlopesFinite.Worst.empty_complexity_formula` gives the exact positive-integer complexity for an empty list of additional rational directions. `DotLean.WorstGrid.reciprocal_card_exact` proves an exact finite grid projection count; in the k=D=1 family the known and target direction both attain the full grid size (`one_one_den_grid`). The full raw nonnegative finite-law formulation (including zero probability atoms) is equivalent to the support-restricted entropy exponent definition by `SlopesFinite.ZeroMass.entBound_iff_raw`, and Theorem B is available directly for such laws by `theoremB_nonnegative`.

