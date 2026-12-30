# Anabelian geometry

[![Lean verification](https://github.com/n-yamaguchi-0729/AnabelianGeometry/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/n-yamaguchi-0729/AnabelianGeometry/actions/workflows/lean.yml)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-235E77)](lean-toolchain)
[![Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-4B6A54)](LICENSE)

[Mathematical guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/anabelian-geometry/) · [Entry points](Nyll/All.lean) · [Full NYLL collection](https://github.com/n-yamaguchi-0729/NYLL) · [Source browser](https://n-yamaguchi-0729.github.io/NYLL/browse/)

What data in a fundamental group determine the field and the curve? This
Lean library treats the absolute Isom problem and reconstruction from
geometrically solvable quotients. In the absolute theorem the field map is
recovered. In the marked results the comparison respects the given projections
to the absolute Galois group.

## Recovering fields

### [Neukirch–Uchida–Pop in characteristic zero](Nyll/NeukirchUchida/FinitelyGenerated.lean#L23)

Every topological isomorphism φ from $G_K$ to $G_L$ is induced by a unique field isomorphism e from the chosen algebraic closure of L to that of K satisfying φ(g) = e⁻¹ge. Its restriction carries L onto K. Passing to outer isomorphisms recovers the isomorphisms from L to K.

K and L are finitely generated extensions of ℚ. Choose an algebraic closure of each field. The transcendence degrees and the actions on algebraic numbers need no prior identification.

### [Positive characteristic and the Frobenius ambiguity](Nyll/NeukirchUchida/Positive/FinitelyGenerated.lean#L27)

A specified topological isomorphism $G_K$ ≃ $G_L$ determines a single Frobenius orbit of isomorphisms from the algebraic closure of L to that of K. The isomorphisms in this orbit identify the perfect closures of the base fields. In particular, the two characteristics coincide.

K and L are finitely generated fields of positive characteristic, with K infinite. The Lean statement uses chosen algebraic closures. Two lifts represent the same orbit when suitable iterates of Frobenius make them agree.

### [Local fields with the upper ramification filtration](Nyll/NeukirchUchida/Local/Reconstruction.lean#L52)

A continuous isomorphism $G_K$ ≃ $G_L$ preserving the upper ramification groups at each real index is realized by a unique isomorphism of separable closures carrying L onto K. Its conjugation action realizes the given isomorphism on the full absolute Galois groups.

K and L are nonarchimedean local fields. The comparison must preserve each level of the upper numbering. The statement covers equal and mixed characteristic, including residue characteristic 2.

## Recovering hyperbolic curves

### [Absolute reconstruction of hyperbolic curves](Nyll/AnabelianGeometry/GrothendieckConjecture/Absolute/FinitelyGeneratedFullIsom.lean#L84)

A topological isomorphism between the full arithmetic étale fundamental groups determines a unique pair consisting of a base field isomorphism l ≃ k and a curve isomorphism over it. A choice of étale path realizes the given representative. The pair is unique, while the theorem asks only for existence of the path.

Take nonempty opens X and Y of smooth proper geometrically integral curves over finitely generated characteristic-zero fields k and l, with geometric base points. The source satisfies 2g − 2 + r > 0, where r counts geometric boundary points. Proper curves and type (1,1) are included. No identification of arithmetic quotients is supplied.

### [Metabelian reconstruction in characteristic zero](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/NumberField/MixedQuotient/MetabelianCurveReconstruction.lean#L28)

An isomorphism of the arithmetic groups with metabelian geometric kernel, commuting with the maps to $G_k$, determines a unique k-isomorphism of curves inducing the specified action on the full geometric abelianization. The action on the abelianization is the comparison used for uniqueness.

The base k is finitely generated over ℚ. The curves are nonempty opens of smooth proper geometrically connected curves over k. Choose a separable closure and the generic markings. The source is hyperbolic and its genus and number of geometric boundary points differ as a pair from (1,1). The boundary may be empty.

### [Three-step reconstruction in characteristic zero](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/NumberField/ThreeStep/EtaleThreeStepOpenCurveReconstruction.lean#L35)

A marked outer isomorphism of the arithmetic quotients with three-step solvable geometric kernels determines a unique isomorphism over k realizing its geometric abelian action. The extra step includes the once-punctured elliptic case.

Let k be finitely generated over ℚ. Take nonempty opens of smooth proper geometrically integral curves over k. The source satisfies 2g − 2 + r > 0. Use the marked projections to $G_k$ and a coefficient set containing at least one prime.

### [Metabelian reconstruction over a finite field](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/FiniteField/MixedQuotient/HyperbolicEtaleMetabelian.lean#L49)

A marked isomorphism between the geometrically metabelian quotients gives a semilinear curve isomorphism. It realizes the induced action on the first arithmetic quotient up to geometric conjugation. This records the action even when the curves are proper.

Use a common finite field k and a chosen algebraic closure. Both curves are opens of smooth proper geometrically integral curves with geometric points. The source is hyperbolic of type other than (1,1). The comparison is continuous and commutes with projection to $G_k$.

### [Three-step reconstruction over a finite field](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/FiniteField/ThreeStep/ThreeStepSmoothCurveReconstruction.lean#L26)

The existence of a marked isomorphism of the arithmetic three-step quotients implies that the curves are isomorphic as schemes. The conclusion is an existence statement and includes type (1,1).

Both curves are smooth, separated, geometrically integral and of finite type over the same finite field, with geometric base points. The source is geometrically hyperbolic. The topological group isomorphism preserves the two projections to the absolute Galois group of the base.

## The geometric subgroup and its outer action

### [Tamagawa’s characterization of the geometric subgroup](Nyll/AnabelianGeometry/ArithmeticIsomorphisms/GeometricKernel/SmoothCurve.lean#L55)

The image of the geometric étale fundamental group is the greatest closed normal subgroup of the arithmetic fundamental group that is topologically finitely generated. This identifies the geometric subgroup from the topological group alone.

The curve is smooth of relative dimension one, quasi-compact and quasi-separated over a finitely generated extension of ℚ. Its base change to a separable closure is connected. Choose a geometric point on that base change. Hyperbolicity is unnecessary.

### [Belyi’s faithful outer Galois action](Nyll/ModuliOfCurves/Belyi/Projective.lean#L51)

The absolute Galois group of k acts faithfully by outer automorphisms on the full geometric étale fundamental group of the projective line punctured at 0, 1 and ∞. Thus every nonidentity Galois element has nontrivial outer action.

The field k is algebraic over ℚ. Base change the punctured line to an algebraic closure of k and choose any geometric point with separably closed source. The group retains all finite étale covers.

## Further reading

[Full affine Isom over number fields](Nyll/AnabelianGeometry/GrothendieckConjecture/Full/NumberField/AffineCurves/NumberFieldFullAffineIsom.lean) · [Pro-ℓ metabelian Isom in genus zero](Nyll/AnabelianGeometry/GrothendieckConjecture/MStep/GenusZero/Metabelian/PuncturedCurves/PuncturedGenusZeroIsom.lean) · [Index of results in Metabelian geometry of hyperbolic curves I](Nyll/Papers/Yamaguchi26MetabelianGeometryI.lean)

## Use this library

The [toolchain](lean-toolchain) selects **Lean 4.37.0**. The
[manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) at `b19a33db3379` and [Stacks](https://github.com/n-yamaguchi-0729/Stacks/tree/eb0a4de82637b391b4d9847df34c25de628507db) at `eb0a4de82637`.
Use one `Nyll` dependency per project. To combine distributions, use
[NYLL](https://github.com/n-yamaguchi-0729/NYLL) instead.

Add this block to the consuming project's `lakefile.toml`.

```toml
[[require]]
name = "Nyll"
git = "https://github.com/n-yamaguchi-0729/AnabelianGeometry.git"
rev = "main"
```

Run `lake update Nyll` in the consuming project and commit its generated
`lake-manifest.json` to keep the resolved revisions. For the entire
distribution use `import Nyll`. For a narrower import, choose the line
you need from these examples.

```lean
import Nyll.AnabelianGeometry.All
import Nyll.NeukirchUchida.All
import Nyll.ModuliOfCurves.Belyi.Projective
import Nyll.Papers.Yamaguchi26MetabelianGeometryI
```

## Build and verification

Run these commands from the root of a checkout with the committed manifest.

```sh
lake exe cache get
lake --wfail build +Nyll
```

The first command fetches Mathlib’s cache. The second builds the `Nyll`
entry point and its imports with warnings treated as failures. This edition
contains **11,096 Lean source files** and depends on **17,745 Stacks modules**
through direct and transitive imports. These are source counts.

For verification, check the Lean build, the declaration audit, NanoDa and
Lean kernel replay in the [workflow](https://github.com/n-yamaguchi-0729/AnabelianGeometry/actions/workflows/lean.yml).
Inspect the run for the exact commit and the outcome of each stage.
The Lean declarations specify the statements and assumptions.
Their mathematical interpretation requires separate review.

## Authorship and license

[Naganori Yamaguchi](https://github.com/n-yamaguchi-0729) sets the mathematical goals and scope, directs development and maintains NYLL. OpenAI Codex wrote the original NYLL code under his direction.

<!-- nyll-publication:credits:begin -->
Original NYLL code and documentation are copyright © 2026 Naganori Yamaguchi and released under the [Apache License 2.0](LICENSE), except where a file specifies otherwise. See [NOTICE](NOTICE) for third-party credits. Upstream authors retain their rights. An absent copyright notice does not transfer ownership to NYLL.

The source history includes work from [Anthropic’s Fermat’s Last Theorem project](https://github.com/anthropics/fermats-last-theorem), earlier FLT contributors and Mathlib. The source maps in this distribution preserve the upstream notices and earlier attributions.

[pi1 attribution](Nyll/EtaleFundamentalGroups/Pi1/ATTRIBUTION.md) · [License](Nyll/EtaleFundamentalGroups/Pi1/LICENSE) · [Historical source manifest](Nyll/EtaleFundamentalGroups/Pi1/UPSTREAM.json)
<!-- nyll-publication:credits:end -->
