/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.AbsoluteTensorDiagonal

/-! # Brauer localization on the finite stages of the chosen global closure -/

@[expose] public section

open AlgebraicNumberTheory.Valuations ContinuousCohomology IsDedekindDomain NumberField
open LocalClassFieldTheory
open scoped NumberField TensorProduct

noncomputable section

namespace ClassFieldTheory.Brauer

attribute [local instance] scalarTensorUnitsAction

variable {K : Type} [Field K] [NumberField K]
  (E : FiniteGaloisIntermediateField K (SeparableClosure K)) [NumberField E]

/-- The finite tensor cohomology map to the canonical adic Brauer group. -/
abbrev finiteTensorH2ToBrauer (v : HeightOneSpectrum (𝓞 K)) :=
  finiteTensorH2ToBrauerOfExtension (K := K) (L := ↥E.toIntermediateField) v

omit [NumberField E] in
/-- The finite tensor coordinate retains the original degree-two class. -/
theorem finiteTensorH2ToBrauer_injective (v : HeightOneSpectrum (𝓞 K)) :
    let L : Type := ↥E.toIntermediateField
    Function.Injective (finiteTensorH2ToBrauerOfExtension (K := K) (L := L) v) := by
  intro L
  exact finiteTensorH2ToBrauerOfExtension_injective (L := L) v

/-- The archimedean tensor cohomology map to the actual completion. -/
abbrev infiniteTensorH2ToBrauer (v : InfinitePlace K) :=
  infiniteTensorH2ToBrauerOfExtension (K := K) (L := ↥E.toIntermediateField) v

omit [NumberField K] [NumberField E] in
/-- The archimedean tensor coordinate retains the original degree-two class. -/
theorem infiniteTensorH2ToBrauer_injective (v : InfinitePlace K) :
    let L : Type := ↥E.toIntermediateField
    Function.Injective (infiniteTensorH2ToBrauerOfExtension (K := K) (L := L) v) := by
  intro L
  exact infiniteTensorH2ToBrauerOfExtension_injective (L := L) v

private abbrev stageEmbedding : E →ₐ[K] SeparableClosure K :=
  E.toIntermediateField.val

omit [NumberField K] [NumberField E] in
private theorem relativeInflationOfStageEmbedding (x : relativeBr E) :
    relativeInflationOfEmbedding (stageEmbedding E) x = finiteInflation E x := by
  let i := stageEmbedding E
  let r := embeddedGaloisRestriction (B := K) i
  let s := finiteGaloisRestriction E
  let f := galoisUnitsMap r i.toRingHom (embeddedGaloisRestriction_commutes i)
  let g := finiteInflationCoefficientMap E
  have hg (σ : Gal(SeparableClosure K/K)) : r σ = s σ := by
    apply AlgEquiv.ext
    intro a
    apply i.injective
    exact (embeddedGaloisRestriction_commutes i σ a).trans
      (finiteGaloisRestriction_commutes E σ a).symm
  have hc (a : galoisUnitsRep K E) : f a = g a := rfl
  exact CategoryTheory.ConcreteCategory.congr_hom (map_eq_of_values 2 f g hg hc) x

section
variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K)

/-- Image of a diagonal class in the Brauer group of the finite completion. -/
abbrev finiteTensorDiagonalImage (v : HeightOneSpectrum (𝓞 K))
    (x : continuousCohomology 2 (galoisUnitsRep K L)) :=
  finiteTensorH2ToBrauerOfExtension L v
    (tensorDiagonalH2Class (K := K) (L := L) (v.adicCompletion K) x)

private theorem finiteDiagonalAtEmbedding (v : HeightOneSpectrum (𝓞 K))
    (x : continuousCohomology 2 (galoisUnitsRep K L)) {y : Br K}
    (h : relativeInflationOfEmbedding i x = y) :
    finiteTensorDiagonalImage (L := L) v x = finitePlaceRestriction K v y :=
  (finiteTensorH2ToBrauerOfExtension_diagonal i v x).trans
    (congrArg (finitePlaceRestriction K v) h)

omit [NumberField K] in
/-- Image of a diagonal class in the Brauer group of the infinite completion. -/
abbrev infiniteTensorDiagonalImage (v : InfinitePlace K)
    (x : continuousCohomology 2 (galoisUnitsRep K L)) :=
  infiniteTensorH2ToBrauerOfExtension L v
    (tensorDiagonalH2Class (K := K) (L := L) v.Completion x)

omit [NumberField K] in
private theorem infiniteDiagonalAtEmbedding (v : InfinitePlace K)
    (x : continuousCohomology 2 (galoisUnitsRep K L)) {y : Br K}
    (h : relativeInflationOfEmbedding i x = y) :
    infiniteTensorDiagonalImage (L := L) v x = infinitePlaceRestriction K v y :=
  (infiniteTensorH2ToBrauerOfExtension_diagonal i v x).trans
    (congrArg (infinitePlaceRestriction K v) h)

end

omit [NumberField E] in
/-- The finite map agrees with canonical absolute localization on diagonal classes. -/
theorem finiteTensorH2ToBrauer_diagonal (v : HeightOneSpectrum (𝓞 K))
    (x : continuousCohomology 2 (galoisUnitsRep K E)) :
    finiteTensorDiagonalImage (L := E) v x = finitePlaceRestriction K v (finiteInflation E x) := by
  have h := finiteDiagonalAtEmbedding (K := K) (L := E) (stageEmbedding E) v x
    (y := finiteInflation E x) (relativeInflationOfStageEmbedding E x)
  exact h

omit [NumberField K] [NumberField E] in
/-- The infinite map agrees with canonical absolute localization on diagonal classes. -/
theorem infiniteTensorH2ToBrauer_diagonal (v : InfinitePlace K)
    (x : continuousCohomology 2 (galoisUnitsRep K E)) :
    infiniteTensorDiagonalImage (L := E) v x =
      infinitePlaceRestriction K v (finiteInflation E x) := by
  have h := infiniteDiagonalAtEmbedding (K := K) (L := E) (stageEmbedding E) v x
    (y := finiteInflation E x) (relativeInflationOfStageEmbedding E x)
  exact h

end ClassFieldTheory.Brauer
