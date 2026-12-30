/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPicardExtension
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenAbelPlaces

/-! # Recovering the compact curve from an open geometric Abel diagram -/

public section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

open Divisor

variable {K F L : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [Field L] [Algebra K L]
  (M : CurveModel K F) {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))
  (N : CurveModel K L) {d' : ℕ} (E : RelEffCartierDiv N.toBase d' (𝟙 (Spec (.of K))))

local notation "S" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U₁" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ M.toBase)
local notation "U₂" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap E)) ≫ N.toBase)

/-- An extension of the open correspondence carries precisely the missing places
onto one another, including when the support is empty. -/
theorem mem_modulusSupport_iff_of_extension
    (f : (S ⟶ U₁) ≃ (S ⟶ U₂)) (e : Place K F ≃ Place K L)
    (he : ∀ x, e (M.modulusPlace D x) = N.modulusPlace E (f x)) (v : Place K F) :
    e v ∈ (N.functionFieldModulus E).support ↔ v ∈ (M.functionFieldModulus D).support := by
  rw [← Finset.mem_coe, ← Finset.mem_coe, ← M.compl_range_modulusPlace D,
    ← N.compl_range_modulusPlace E, Set.mem_compl_iff, Set.mem_compl_iff]
  apply not_congr
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    exact ⟨x, e.injective ((he x).trans hy)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨f x, (he x).symm⟩

variable [GeometricallyIntegral M.toBase] [GeometricallyIntegral N.toBase]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K L] [Algebra.EssFiniteType K L]

local notation "J₁" => CommGrp.X (groupScheme M.toBase D)
local notation "J₂" => CommGrp.X (groupScheme N.toBase E)

/-- The generalized Abel diagram and preservation of the forgetful kernel
recover the ordinary Picard map and the unique extension of the open
correspondence, together with the complete linear systems of both models. -/
theorem exists_extension_of_modulusClassTransport_ker
    (f : (S ⟶ U₁) ≃ (S ⟶ U₂)) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ∀ x y : S ⟶ U₁, ψ (modulusAbelDifferencePoint M.toBase D x y) =
      modulusAbelDifferencePoint N.toBase E (f x) (f y))
    (hker : ∀ z, (N.functionFieldModulus E).toPic0 (M.modulusClassTransport D N E ψ z) = 0 ↔
      (M.functionFieldModulus D).toPic0 z = 0)
    (hg : 0 < genusFF K F) (hg' : genusFF K F = genusFF K L) (b : S ⟶ U₁) :
    ∃ φ : Pic0 K F ≃+ Pic0 K L,
      (∀ z, φ ((M.functionFieldModulus D).toPic0 z) =
        (N.functionFieldModulus E).toPic0 (M.modulusClassTransport D N E ψ z)) ∧
      ∃! e : Place K F ≃ Place K L,
        (∀ x, e (M.modulusPlace D x) = N.modulusPlace E (f x)) ∧
        (∀ v, φ (Pic0.placeDifference (M.modulusPlace D b) (M.modulusPlace_deg_eq_one D b) v) =
          Pic0.placeDifference (N.modulusPlace E (f b)) (N.modulusPlace_deg_eq_one E (f b))
            (e v)) ∧
        (∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal) ∧
        (∀ A : Divisor K F, ell (Finsupp.domCongr e A) = ell A) ∧
        ∀ A B : Divisor K F, Finsupp.domCongr e '' {H ∈ completeLinearSystem A | B ≤ H} =
          {H ∈ completeLinearSystem (Finsupp.domCongr e A) | Finsupp.domCongr e B ≤ H} := by
  have hy : Set.Finite (Set.range (N.modulusPlace E ∘ f))ᶜ := by
    rw [f.surjective.range_comp]
    exact N.finite_compl_range_modulusPlace E
  exact Pic0.exists_extension_of_classAbel_ker (M.modulusPlace D) (N.modulusPlace E ∘ f)
    (M.modulusPlace_injective D) ((N.modulusPlace_injective E).comp f.injective)
    (M.finite_compl_range_modulusPlace D) hy hg hg'
    (M.modulusPlace D b) (N.modulusPlace E (f b)) _ _
    (M.functionFieldModulus_modulusPlace_eq_zero D b)
    (N.functionFieldModulus_modulusPlace_eq_zero E (f b))
    (M.functionFieldModulus_modulusPlace_eq_zero D)
    (fun x => N.functionFieldModulus_modulusPlace_eq_zero E (f x))
    _ hker (M.modulusClassTransport_classAbel D N E f ψ hψ b)

end AlgebraicCurve.CurveModel
