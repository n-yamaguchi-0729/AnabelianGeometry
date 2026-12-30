/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedValuationScalarTowers
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Both coefficient homomorphisms of the actual completed generic square -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AnabelianGeometry.WeightFiltration

/-- The literal generic square on the original valuation ring determines
its coefficient homomorphisms on the original fraction field. -/
theorem completedDVR_coefficientFieldMap_eq_of_originalGenericSquare
    {A R F E K L : Type} [CommRing A] [IsDomain A] [CommRing R]
    [Field F] [Field E] [Field K] [Field L]
    [Algebra A F] [IsFractionRing A F] [Algebra R E] [Algebra E L] [Algebra R L]
    [IsScalarTower R E L] [Algebra F E] [Algebra F K] [Algebra K L]
    (i : A →+* R)
    (hi : (algebraMap R E).comp i = (algebraMap F E).comp (algebraMap A F))
    (h : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F) :
    (algebraMap E L).comp (algebraMap F E) = (algebraMap K L).comp (algebraMap F K) := by
  change Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ Spec.map (CommRingCat.ofHom i) =
    Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A F)) at h
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h
  have hRing := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hMap : (algebraMap R L).comp i =
      (algebraMap K L).comp ((algebraMap F K).comp (algebraMap A F)) := hRing
  apply IsFractionRing.ringHom_ext (A := A)
  intro a
  have hi' : algebraMap R E (i a) = algebraMap F E (algebraMap A F a) := RingHom.congr_fun hi a
  have h' := RingHom.congr_fun hMap a
  change algebraMap R L (i a) = algebraMap K L (algebraMap F K (algebraMap A F a)) at h'
  rw [show algebraMap R L (i a) = algebraMap E L (algebraMap R E (i a)) from
    IsScalarTower.algebraMap_apply R E L (i a), hi'] at h'
  exact h'

/-- An original coefficient automorphism compatible with a completed
inertia automorphism fixes the chosen split coefficient field itself. -/
theorem originalAut_fixes_splitField_of_completedCoefficient
    {k F K E L : Type} [Field k] [Field F] [Field K] [Field E] [Field L]
    [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    [Algebra F E] [Algebra E L] [Algebra K L]
    (hb : (algebraMap E L).comp (algebraMap F E) = (algebraMap K L).comp (algebraMap F K))
    (τ : Gal(L/E)) (σ : Gal(K/k))
    (hσ : ∀ z, τ (algebraMap K L z) = algebraMap K L (σ z)) :
    ∃ σF : Gal(K/F), σF.restrictScalars k = σ ∧
      ∀ z, τ (algebraMap K L z) = algebraMap K L (σF z) := by
  have hMap (a : F) : algebraMap E L (algebraMap F E a) = algebraMap K L (algebraMap F K a) :=
    RingHom.congr_fun hb a
  have hFix (a : F) : σ (algebraMap F K a) = algebraMap F K a := by
    apply (algebraMap K L).injective
    rw [← hσ, ← hMap, τ.commutes]
  let σF : Gal(K/F) := AlgEquiv.ofCommutes σ.toRingEquiv hFix
  exact ⟨σF, by ext z; rfl, hσ⟩

end AnabelianGeometry.WeightFiltration
