# AnabelianGeometry (Lean 4.36.0)

[![Lean](https://github.com/n-yamaguchi-0729/AnabelianGeometry/actions/workflows/lean.yml/badge.svg)](https://github.com/n-yamaguchi-0729/AnabelianGeometry/actions/workflows/lean.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

This Lean library studies how arithmetic étale fundamental groups determine curves. It includes affine reconstruction over number fields and finite fields, results for geometrically solvable quotients, and the structure of geometric fundamental groups in characteristic zero. The [mathematical guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/anabelian-geometry/) gives the statements and hypotheses.

## Main results

| Result | Mathematical content |
| --- | --- |
| [Affine étale Isom over a number field](Nyll/AnabelianGeometry/GrothendieckConjecture/Full/NumberField/AffineCurves/NumberFieldFullAffineIsom.lean#L187) | For hyperbolic affine curves over a number field, curve isomorphisms correspond bijectively to continuous outer isomorphisms of the full étale fundamental groups over the absolute Galois group. |
| [Geometric three-step quotient in characteristic zero](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/NumberField/ThreeStep/AffineCurves/NumberFieldThreeStepAffineIsom.lean#L41) | Over a field finitely generated over the rationals, the affine theorem relates curve isomorphisms to the actions on geometric abelianization induced by three-step outer isomorphisms. |
| [Marked full group over a finite field](Nyll/AnabelianGeometry/GrothendieckConjecture/Full/FiniteField/AffineCurves/MarkedAffineCurveIsom.lean#L319) | The affine curve isomorphism map is bijective for the marked full fundamental-group classes in the finite-field theorem. |
| [Three-step reconstruction over a finite field](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/FiniteField/ThreeStep/AffineCurves/ThreeStepAffineCurveReconstruction.lean#L229) | A compatible three-step group isomorphism yields an affine curve isomorphism under the hypotheses of the finite-field theorem. |
| [Mixed quotients over finitely generated fields](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/NumberField/MixedQuotient/PuncturedCurves/FinitelyGeneratedMixedPuncturedCurveReconstruction.lean#L30) | With at least three geometric punctures on the source, a marked mixed isomorphism gives the full geometric abelian action of a unique curve isomorphism over a characteristic-zero finitely generated field. |
| [Mixed quotients over finite fields](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/FiniteField/MixedQuotient/AffineCurves/MixedAffineCurveReconstruction.lean#L256) | With at least three geometric punctures on the source and a prime in the selected set different from the characteristic, the reconstructed semilinear isomorphism realizes the marked first quotient up to geometric conjugation. |
| [The pro-ℓ metabelian Isom theorem](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/GenusZero/Metabelian/PuncturedCurves/PuncturedGenusZeroIsom.lean#L42) | For hyperbolic genus-zero curves over a field finitely generated over the rationals, curve isomorphisms correspond to marked outer isomorphisms of the geometrically pro-ℓ metabelian groups. |

## Public API

Use [leanprover/lean4:v4.36.0](lean-toolchain) and the Mathlib revision pinned in
[lake-manifest.json](lake-manifest.json). Add this dependency to your project’s
lakefile.toml:

```toml
[[require]]
name = "Nyll"
git = "https://github.com/n-yamaguchi-0729/AnabelianGeometry.git"
rev = "main"
```

Run `lake update Nyll`, then commit your generated lake-manifest.json to retain
the resolved revisions. Import the library in a Lean file:

```lean
import Nyll.AnabelianGeometry.All
```

The standalone distributions share the package name Nyll. Choose one distribution;
for several libraries together, use [NYLL](https://github.com/n-yamaguchi-0729/NYLL).

To build a checkout of this repository, run from its root:

```sh
lake exe cache get
lake --wfail build
```

## Continuous integration

The [Lean workflow](https://github.com/n-yamaguchi-0729/AnabelianGeometry/actions/workflows/lean.yml)
builds the library, audits declarations and axioms, and checks exported proofs
with the independent NanoDa checker. The official Lean checker also replays
each project module against its compiled imports; the job requires the exact
audited module set. The separate whole-environment replay, including external
dependencies, is available through the `full-kernel-replay` manual input.

## Authorship

All original code in this library is written by OpenAI Codex.

[Naganori Yamaguchi](https://github.com/n-yamaguchi-0729) sets the mathematical
goals and scope, directs development, and maintains the library.

## License and acknowledgements

<!-- nyll-publication:credits:begin -->
Apache License 2.0. See [LICENSE](LICENSE).

Included adaptations from [pi1](https://github.com/chrisflav/pi1) and [Anthropic’s Fermat’s Last Theorem project](https://github.com/anthropics/fermats-last-theorem) retain their source-specific copyrights and authors.
The included-file inventories and preserved upstream notices are in [NOTICE](NOTICE).
<!-- nyll-publication:credits:end -->
