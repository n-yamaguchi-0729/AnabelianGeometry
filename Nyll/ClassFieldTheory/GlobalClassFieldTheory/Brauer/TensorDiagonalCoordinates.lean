/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalComponent
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.FiniteLocalizedStage
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.InfiniteLocalizedStage
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.TensorBrauerLocalization

/-! # Local coordinates of the actual diagonal Brauer cocycle -/

@[expose] public section

noncomputable section

open AlgebraicNumberTheory.Valuations ContinuousCohomology IsDedekindDomain NumberField
open scoped NumberField TensorProduct

namespace ClassFieldTheory.Brauer

variable {K : Type} [Field K] [NumberField K]

section

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

omit [NumberField K] in
/-- Tensor diagonal of the dehomogenized cocycle representing the original class. -/
abbrev tensorDiagonalCocycleClass (F : Type) [Field F] [Algebra K F]
    (z : cocycles (galoisUnitsRep K L) 2) :=
  groupCohomology.map (MonoidHom.id (Gal(L/K)))
    (tensorDiagonalRepHom (K := K) (L := L) F) 2
    (groupCohomology.H2π (underlyingIntegerRep (galoisUnitsRep K L))
      (dehomogenizeTwoOriginal (galoisUnitsRep K L) z))

omit [NumberField K] [IsGalois K L] in
private theorem tensorDiagonalCocycleClass_eq (F : Type) [Field F] [Algebra K F]
    (z : cocycles (galoisUnitsRep K L) 2) :
    tensorDiagonalCocycleClass (K := K) (L := L) F z =
      tensorDiagonalH2Class (K := K) (L := L) F (π (galoisUnitsRep K L) 2 z) := by
  unfold tensorDiagonalCocycleClass tensorDiagonalH2Class
  let d := groupCohomology.map (A := underlyingIntegerRep (galoisUnitsRep K L))
    (MonoidHom.id (Gal(L/K))) (tensorDiagonalRepHom (K := K) (L := L) F) 2
  exact congrArg (fun a => d a) (discreteOriginalH2Equiv_π (galoisUnitsRep K L) z).symm

omit [NumberField K] in
/-- The dehomogenized tensor diagonal class vanishes in degree two. -/
def tensorDiagonalCocycleVanishes (F : Type) [Field F] [Algebra K F]
    (z : cocycles (galoisUnitsRep K L) 2) : Prop :=
  tensorDiagonalCocycleClass (K := K) (L := L) F z = 0

private theorem finiteDiagonalCocycleEqZero
    (v : HeightOneSpectrum (𝓞 K))
    (f : continuousCohomology 2 (galoisUnitsRep K L) → Br K)
    (hf : ∀ x, finiteTensorDiagonalImage (K := K) (L := L) v x =
      finitePlaceRestriction K v (f x))
    (z : cocycles (galoisUnitsRep K L) 2)
    (hz : finitePlaceRestriction K v (f (π (galoisUnitsRep K L) 2 z)) = 0) :
    tensorDiagonalCocycleVanishes (K := K) (L := L) (v.adicCompletion K) z := by
  unfold tensorDiagonalCocycleVanishes
  refine (tensorDiagonalCocycleClass_eq (K := K) (L := L) (v.adicCompletion K) z).trans ?_
  exact finiteTensorH2ToBrauerOfExtension_injective (K := K) (L := L) v
    (((hf (π (galoisUnitsRep K L) 2 z)).trans hz).trans
      (finiteTensorH2ToBrauerOfExtension L v).map_zero.symm)

omit [NumberField K] in
private theorem infiniteDiagonalCocycleEqZero
    (v : InfinitePlace K)
    (f : continuousCohomology 2 (galoisUnitsRep K L) → Br K)
    (hf : ∀ x, infiniteTensorDiagonalImage (K := K) (L := L) v x =
      infinitePlaceRestriction K v (f x))
    (z : cocycles (galoisUnitsRep K L) 2)
    (hz : infinitePlaceRestriction K v (f (π (galoisUnitsRep K L) 2 z)) = 0) :
    tensorDiagonalCocycleVanishes (K := K) (L := L) v.Completion z := by
  unfold tensorDiagonalCocycleVanishes
  refine (tensorDiagonalCocycleClass_eq (K := K) (L := L) v.Completion z).trans ?_
  exact infiniteTensorH2ToBrauerOfExtension_injective (K := K) (L := L) v
    (((hf (π (galoisUnitsRep K L) 2 z)).trans hz).trans
      (infiniteTensorH2ToBrauerOfExtension L v).map_zero.symm)

end

/-- Vanishing in the canonical finite completion kills the original tensor-unit coordinate. -/
theorem finitePlaceTensorDiagonalH2_eq_zero_of_localization
    (v : HeightOneSpectrum (𝓞 K))
    (E : FiniteGaloisIntermediateField K (SeparableClosure K)) [NumberField E]
    (z : cocycles (galoisUnitsRep K E) 2)
    (hz : finitePlaceRestriction K v
      (finiteInflation E (π (galoisUnitsRep K E) 2 z)) = 0) :
    tensorDiagonalCocycleVanishes (K := K) (L := E) (v.adicCompletion K) z := by
  have h := finiteDiagonalCocycleEqZero (K := K) (L := E) v
  have hd := finiteTensorH2ToBrauer_diagonal E v
  exact h (fun x => finiteInflation E x) hd z hz

omit [NumberField K] in
/-- Vanishing in the canonical infinite completion kills the archimedean tensor coordinate. -/
theorem infinitePlaceTensorDiagonalH2_eq_zero_of_localization
    (v : InfinitePlace K)
    (E : FiniteGaloisIntermediateField K (SeparableClosure K)) [NumberField E]
    (z : cocycles (galoisUnitsRep K E) 2)
    (hz : infinitePlaceRestriction K v
      (finiteInflation E (π (galoisUnitsRep K E) 2 z)) = 0) :
    tensorDiagonalCocycleVanishes (K := K) (L := E) v.Completion z := by
  have h := infiniteDiagonalCocycleEqZero (K := K) (L := E) v
  have hd := infiniteTensorH2ToBrauer_diagonal E v
  exact h (fun x => finiteInflation E x) hd z hz

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

omit [NumberField L] [FiniteDimensional K L] in
/-- A principal relative idele has the original diagonal in its finite tensor coordinate. -/
theorem finitePlaceTensorDiagonal_principal (v : HeightOneSpectrum (𝓞 K)) (x : Lˣ) :
    Additive.ofMul (RelativeIdeleGroup.finiteComponent (K := K) (L := L) v
      (RelativeIdeleGroup.principalIdele K L x)) =
      tensorDiagonalRepHom (v.adicCompletion K) (Additive.ofMul x) := by
  apply Additive.toMul.injective
  apply Units.ext
  change relativeAdeleFiniteComponent (K := K) (L := L) v
    ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)) = 1 ⊗ₜ[K] (x : L)
  rw [relativeAdeleFiniteComponent_tmul]
  rfl

omit [NumberField L] [FiniteDimensional K L] in
/-- A principal relative idele has the original diagonal in its infinite tensor coordinate. -/
theorem infinitePlaceTensorDiagonal_principal (v : InfinitePlace K) (x : Lˣ) :
    Additive.ofMul (RelativeIdeleGroup.infiniteComponent (K := K) (L := L) v
      (RelativeIdeleGroup.principalIdele K L x)) =
      tensorDiagonalRepHom v.Completion (Additive.ofMul x) := by
  apply Additive.toMul.injective
  apply Units.ext
  change relativeAdeleInfiniteComponent (K := K) (L := L) v
    ((1 : NumberField.AdeleRing (𝓞 K) K) ⊗ₜ[K] (x : L)) = 1 ⊗ₜ[K] (x : L)
  rw [relativeAdeleInfiniteComponent_tmul]
  rfl

end ClassFieldTheory.Brauer
