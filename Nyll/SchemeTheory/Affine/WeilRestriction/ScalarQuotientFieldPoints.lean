/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientGroupScheme

/-! # Actual scalar-quotient classes give all points of the norm open over a field -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite Module

namespace SchemeTheory.Affine.ScalarQuotientSchemePresheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R A k : Type u} [CommRing R] [CommRing A] [Algebra R A] [Field k]
  {n : ℕ} (b : Basis (Fin (n + 1)) R A) (t : Spec (.of k) ⟶ Spec (.of R))

private theorem exists_unit_chart_on_field (f : Over.mk t ⟶ representingObject b) :
    ∃ j, IsUnit (pointAlgHom b f (ProjectiveUnitCharts.chartElement b j)) := by
  let d := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  let φ := pointAlgHom b f
  have : Nontrivial Γ(Spec (.of k), ⊤) := d.toEquiv.nontrivial
  obtain ⟨j, hj⟩ : ∃ j, φ (ProjectiveUnitCharts.chartElement b j) ≠ 0 := by
    by_contra! h
    have hle : Ideal.span (Set.range (ProjectiveUnitCharts.chartElement b)) ≤
        RingHom.ker φ.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.mpr (h j)
    have h₁ : φ 1 = 0 := RingHom.mem_ker.mp (hle (by
      rw [ProjectiveUnitCharts.span_chartElement]
      exact Submodule.mem_top))
    have hz : (1 : Γ(Spec (.of k), ⊤)) = 0 := (map_one φ).symm.trans h₁
    exact one_ne_zero hz
  refine ⟨j, ?_⟩
  let x : Γ(Spec (.of k), ⊤) := φ (ProjectiveUnitCharts.chartElement b j)
  have hu : IsUnit (d x) :=
    isUnit_iff_ne_zero.mpr (fun h => hj (d.injective (h.trans (map_zero d).symm)))
  have h : IsUnit (d.symm (d x)) := hu.map d.symm
  rw [d.symm_apply_apply] at h
  exact h

/-- A field-valued point lies on an actual normalized chart. The scalar
quotient therefore gives a bijection over the original field. -/
theorem comparison_bijective_app_of_field :
    Function.Bijective ((comparison b).app (op (Over.mk t))) := by
  constructor
  · intro x y hxy
    let f := ((comparison b).app (op (Over.mk t)) x).down
    obtain ⟨j, hj⟩ := exists_unit_chart_on_field b t f
    apply ULift.ext
    exact ScalarQuotientPresheaf.quotientPoint_injective_on_chart b (pointAlgHom b f) j hj
      x.down y.down (pointAlgHom_comparison_app b _ x).symm
      ((comparison_app_eq_iff b _ y f).mp hxy.symm)
  · intro y
    obtain ⟨j, hj⟩ := exists_unit_chart_on_field b t y.down
    obtain ⟨x, hx⟩ := ScalarQuotientPresheaf.quotientPoint_surjective_on_chart b
      (pointAlgHom b y.down) j hj
    exact ⟨ULift.up x, (comparison_app_eq_iff b _ (ULift.up x) y.down).mpr hx⟩

include b in
/-- Sheafification preserves the actual scalar quotient on field-valued tests. -/
theorem toSheafify_bijective_app_of_field :
    Function.Bijective ((toSheafify (Scheme.fppfTopology.over (Spec (.of R)))
      (liftedGroupPresheaf R A ⋙ forget CommGrpCat.{u + 1})).app (op (Over.mk t))) := by
  let v := op (Over.mk t)
  let e := (sheafifiedComparisonIso b).app v
  let η := (toSheafify (Scheme.fppfTopology.over (Spec (.of R)))
    (liftedGroupPresheaf R A ⋙ forget CommGrpCat.{u + 1})).app v
  have h : η ≫ e.hom = (comparison b).app v :=
    NatTrans.congr_app (toSheafify_sheafifiedComparisonIso b) v
  have hbij := comparison_bijective_app_of_field b t
  constructor
  · intro x y hxy
    apply hbij.injective
    rw [← h]
    exact congrArg e.hom hxy
  · intro y
    obtain ⟨x, hx⟩ := hbij.surjective (e.hom y)
    rw [← h] at hx
    refine ⟨x, (ConcreteCategory.bijective_of_isIso e.hom).injective ?_⟩
    exact hx

end SchemeTheory.Affine.ScalarQuotientSchemePresheaf
