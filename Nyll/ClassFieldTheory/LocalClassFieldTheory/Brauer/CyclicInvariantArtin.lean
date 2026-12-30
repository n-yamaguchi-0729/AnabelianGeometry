/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CyclicReciprocityComparison

/-! # The cyclic Brauer invariant and the arithmetic Artin map -/

@[expose] public section

open LocalFieldTheory (localNormSubgroup)

noncomputable section

open CategoryTheory LocalClassFieldTheory LocalFieldTheory Module
open ClassFieldTower.Cohomology LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

namespace ClassFieldTheory.Brauer

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (E : FiniteGaloisIntermediateField K (SeparableClosure K))
  [IsCyclic Gal(E/K)] [IsAbelianGalois K E]
  (g : Gal(E/K)) (hg : ∀ x : Gal(E/K), x ∈ Subgroup.zpowers g)

private def cyclicInvariantMatchesArtin (a : Kˣ) : Prop :=
  localBrauerInvariant K (cyclicBrauerClass E g hg a) =
    finiteCyclicArithmeticCharacter g hg (Additive.ofMul ((abelianLocalArtinMap K E a)⁻¹))

section DiagonalStage

local notation "Ω" => SeparableClosure K

attribute [local instance] stageSeparableClosureAlgebra
attribute [local instance] embeddedStageSpectralNormedField embeddedStageSpectralValuativeRel
  embeddedStageSpectralLocalField

variable (F : IntermediateField K (SeparableClosure K)) [FiniteDimensional K F]

attribute [local instance] corestrictionStageAlgebra corestrictionStageSMul

private theorem cyclicInvariant_eq_artin_of_evaluated_range
    (D : FiniteGaloisIntermediateField (↥F) (SeparableClosure (↥F)))
    (j : Ω ≃ₐ[↥F] SeparableClosure (↥F))
    (q : Gal(↥D.toIntermediateField/↥F) ≃* Gal(E/K))
    (hp : ∀ σ, finiteGaloisRestriction E (embeddedAbsoluteRestrictionHom K F j σ) =
      q (finiteGaloisRestriction D σ))
    (a : Kˣ) (b : Fˣ)
    (hnorm : abelianLocalArtinMap K E (normUnits K F b) = abelianLocalArtinMap K E a)
    (t : CyclicArtinEvaluation F D q g hg b (abelianLocalArtinMap K E a)) :
    cyclicInvariantMatchesArtin K E g hg a := by
  obtain ⟨hc, t, ht, hq, hvalue⟩ := t
  exact cyclicInvariant_eq_of_unramified_comparison K E g hg F D j q
    t ht hq hp a b hnorm hvalue

private theorem cyclicInvariant_eq_artin_of_conjugated_unramified_stage
    (B : Type u) [Field B] [Algebra F B] [FiniteDimensional F B] [IsAbelianGalois F B]
    [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation B)]
    [IsIntegralClosure 𝒪[B] 𝒪[F] B] [Module.Finite 𝒪[F] 𝒪[B]]
    [IsUnramifiedValuedExtension F B]
    (D : FiniteGaloisIntermediateField (↥F) (SeparableClosure (↥F)))
    (j : Ω ≃ₐ[↥F] SeparableClosure (↥F))
    (c : B ≃ₐ[↥F] (↥D.toIntermediateField)) (e : Gal(B/F) ≃* Gal(E/K))
    (hp : ∀ σ, finiteGaloisRestriction E (embeddedAbsoluteRestrictionHom K F j σ) =
      e (AlgEquiv.autCongr c.symm (finiteGaloisRestriction D σ)))
    (a : Kˣ) (b : Fˣ)
    (hnorm : abelianLocalArtinMap K E (normUnits K F b) = abelianLocalArtinMap K E a)
    (hupper : abelianLocalArtinMap F B b = e.symm (abelianLocalArtinMap K E a)) :
    cyclicInvariantMatchesArtin K E g hg a := by
  let p : Gal(↥D.toIntermediateField/↥F) ≃* Gal(E/K) := (AlgEquiv.autCongr c.symm).trans e
  obtain ⟨t⟩ := nonempty_cyclicArtinEvaluation_of_algEquiv F D B c.symm e g hg b
    (abelianLocalArtinMap K E a) hupper
  exact cyclicInvariant_eq_artin_of_evaluated_range K E g hg F D j p hp a b hnorm t

variable (C : IntermediateField K (SeparableClosure K))
  [FiniteDimensional K C] [Algebra F C] [IsScalarTower K F C]
  [FiniteDimensional F C] [relativeAbelian : IsAbelianGalois F C]
  [Algebra (↥E.toIntermediateField) C]
  [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation C)]
  [IsIntegralClosure 𝒪[C] 𝒪[F] C] [Module.Finite 𝒪[F] 𝒪[C]]
  [IsUnramifiedValuedExtension F C]

omit [IsScalarTower K F C] in
/-- The unramified calculation after transporting through the exact embedded Galois stage. -/
private theorem cyclicInvariant_eq_artin_of_diagonal_range
    (D : FiniteGaloisIntermediateField (↥F) (SeparableClosure (↥F)))
    (j : Ω ≃ₐ[↥F] SeparableClosure (↥F))
    (c : (↥C) ≃ₐ[↥F] (↥D.toIntermediateField))
    (hc : ∀ y : C, D.toIntermediateField.val (c y) = j (C.val y))
    (e : Gal(C/F) ≃* Gal(E/K))
    (hEC : ∀ (σ : Gal(C/F)) (x : E),
      C.val (σ (algebraMap E C x)) = E.toIntermediateField.val (e σ x))
    (a : Kˣ) (b : Fˣ)
    (hnorm : abelianLocalArtinMap K E (normUnits K F b) = abelianLocalArtinMap K E a)
    (hupper : abelianLocalArtinMap F C b = e.symm (abelianLocalArtinMap K E a)) :
    cyclicInvariantMatchesArtin K E g hg a :=
  cyclicInvariant_eq_artin_of_conjugated_unramified_stage K E g hg F C D j c e
    (diagonalRangeRestriction_apply K E F C D j c hc e hEC) a b hnorm hupper

omit [IsScalarTower K F C] in
private theorem cyclicInvariant_eq_artin_of_diagonal_stage
    (e : Gal(C/F) ≃* Gal(E/K))
    (hFC : ∀ x : F, C.val (algebraMap F C x) = (x : Ω))
    (hEC : ∀ (σ : Gal(C/F)) (x : E),
      C.val (σ (algebraMap E C x)) = E.toIntermediateField.val (e σ x))
    (a : Kˣ) (b : Fˣ)
    (hnorm : abelianLocalArtinMap K E (normUnits K F b) = abelianLocalArtinMap K E a)
    (hupper : abelianLocalArtinMap F C b = e.symm (abelianLocalArtinMap K E a)) :
    cyclicInvariantMatchesArtin K E g hg a := by
  let : IsGalois F C := relativeAbelian.toIsGalois
  obtain ⟨D, j, c, hc⟩ := exists_diagonalStageFieldRangeComparison K F C hFC
  exact cyclicInvariant_eq_artin_of_diagonal_range K E g hg F C D j c
    hc e hEC a b hnorm hupper

end DiagonalStage

private theorem cyclicInvariant_eq_artin_of_chosen_diagonal
    (H : Subgroup Gal(cyclicLocalUnramifiedCompositum K E.toIntermediateField/K))
    (hmap : H.map (cyclicLocalOriginalRestriction K E.toIntermediateField) =
      (⊤ : Subgroup Gal(E/K)))
    (hU : Function.Injective ((cyclicLocalUnramifiedRestriction K E.toIntermediateField).comp
      H.subtype))
    (hdegree : Module.finrank (IntermediateField.fixedField H)
        (cyclicLocalUnramifiedCompositum K E.toIntermediateField) = Module.finrank K E)
    (a : Kˣ) :
    cyclicInvariantMatchesArtin K E g hg a := by
  let L := E.toIntermediateField
  let C := cyclicLocalUnramifiedCompositum K L
  let F := cyclicLocalDiagonalField K L H
  let := cyclicCompositumFinite K L
  let := cyclicDiagonalBaseFinite K L H
  let := cyclicLocalDiagonalAlgebra K L H
  let := cyclicDiagonalScalarTower K L H
  let := cyclicDiagonalRelativeFinite K L H
  let := cyclicDiagonalRelativeGalois K L H
  let := (cyclicDiagonalRelativeGalois K L H).to_isSeparable
  let := cyclicDiagonalBaseNormedField K L H
  let := cyclicDiagonalBaseValuativeRel K L H
  let := cyclicDiagonalBaseLocalField K L H
  let := cyclicCompositumNormedField K L
  let := cyclicCompositumValuativeRel K L
  let := cyclicCompositumLocalField K L
  let := cyclicDiagonalValuationExtension K L H
  let := localCompleteDVF_integerRing_isIntegralClosure F C
  let := cyclicDiagonalIntegerRingFinite K L H
  let e := cyclicLocalDiagonalGaloisEquiv K L H hmap hdegree
  let := cyclicLocalDiagonalRelative_isAbelianGalois K L H e
  let := cyclicLocalUnramifiedDiagonal_isUnramified K L H hU
  let σ := abelianLocalArtinMap K E a
  obtain ⟨b, hnorm, hupper⟩ := exists_cyclicLocalDiagonalArtinNorm K L H hmap hdegree σ
  let : Algebra L C := (L.inclusion (show L ≤ C from le_sup_left)).toRingHom.toAlgebra
  let : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq' rfl
  have heC (τ : Gal(C/F)) (x : E) :=
    cyclicLocalDiagonalGaloisEquiv_apply_ambient K L H hmap hdegree τ x
  have hFC (x : F) : C.val (algebraMap F C x) = (x : SeparableClosure K) := rfl
  exact cyclicInvariant_eq_artin_of_diagonal_stage K E g hg F C e
    hFC heC a b hnorm hupper

/-- The canonical local invariant of the actual cyclic carry class evaluates
the cyclic character at the arithmetic Artin value of the original unit. -/
theorem localBrauerInvariant_cyclicBrauerClass_eq_artin (a : Kˣ) :
    localBrauerInvariant K (cyclicBrauerClass E g hg a) =
      finiteCyclicArithmeticCharacter g hg
        (Additive.ofMul ((LocalClassFieldTheory.abelianLocalArtinMap K E a)⁻¹)) := by
  obtain ⟨H, hmap, hU, hdegree⟩ := exists_cyclicLocalUnramifiedDiagonal K E.toIntermediateField
  exact cyclicInvariant_eq_artin_of_chosen_diagonal K E g hg H hmap hU.1 hdegree a

end ClassFieldTheory.Brauer
