/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0

/-! # Dimension of the unit sheaf on an iterated fibre

Transport bijectivity of the scalar map by pasting pullbacks. The
dimension computation then takes place entirely on the final fibre.
-/

public section

universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem finrank_unit_of_bijective (q : X ⟶ Spec (.of k)) (𝒲 : X.TwoAffineOpenCover)
    (h : Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom) :
    Module.finrank k (𝒲.sectionsOf q (SheafOfModules.unit X.ringCatSheaf)).H0 = 1 := by
  let := algebraOfHom q ⊤
  let := moduleSectionsOfHom q (SheafOfModules.unit X.ringCatSheaf) ⊤
  obtain ⟨e, _⟩ := 𝒲.exists_linearEquiv_sectionsOf_H0 q (SheafOfModules.unit X.ringCatSheaf)
  have bij : Function.Bijective (algebraMap k Γ(X, ⊤)) := by
    change Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ le_top).hom
    erw [appLE_top_top_eq_appTop]
    exact h
  let scalar : k ≃ₗ[k] Γ(X, ⊤) := LinearEquiv.ofBijective (Algebra.linearMap k Γ(X, ⊤)) bij
  rw [← e.finrank_eq]
  change Module.finrank k Γ(X, ⊤) = 1
  exact scalar.finrank_eq.symm.trans (Module.finrank_self k)

theorem finrank_H0_unit_fibre_eq_one_of_bijective_sections
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (k : Type u) [Field k]
    (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (Limits.pullback (Limits.pullback.snd c t)
      s).TwoAffineOpenCover) :
    Module.finrank k (𝒲.sectionsOf (Limits.pullback.snd (Limits.pullback.snd c t) s)
      (SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) s).ringCatSheaf)).H0 = 1 := by
    have direct (u : Spec (.of k) ⟶ Spec (.of R)) :
        Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫
          (Limits.pullback.snd c u).appTop).hom := by
      let : Algebra R k := (Spec.preimage u).hom.toAlgebra
      have eq : specMap R k = u := Spec.map_preimage u
      rw [← eq]
      have bij := hH0 k
      change Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫
        (Limits.pullback.snd c (specMap R k)).appLE ⊤ ⊤ le_top).hom at bij
      erw [appLE_top_top_eq_appTop] at bij
      exact bij
    apply finrank_unit_of_bijective
    rw [← pullbackLeftPullbackSndIso_hom_snd c t s, Scheme.Hom.comp_appTop, ← Category.assoc]
    let e := pullbackLeftPullbackSndIso c t s
    have : IsIso e.hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.hom.op))
    exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).comp
      (direct (s ≫ t))

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
