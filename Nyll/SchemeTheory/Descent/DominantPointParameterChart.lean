/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Nyll.SchemeTheory.Descent.StalkSpreadingOpen
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSource

/-! # Extending a dominant coefficient point on a prescribed principal open -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace EtaleFundamentalGroups

/-- A finite-type stage through a dominant field preimmersion admits a
section over an open neighbourhood of the generic point. The neighbourhood
can be chosen so that all its field points lift with the given denominator
nonzero. -/
theorem exists_dominantPoint_parameterChart
    {Y : Scheme} [IsIntegral Y] [IsLocallyNoetherian Y] {K : Type} [Field K]
    (q : Spec (.of K) ⟶ Y) [IsDominant q] [IsPreimmersion q]
    (R : Subalgebra ℤ K) (hR : R.FG) (u : Spec (.of R) ⟶ Y)
    (hu : Spec.algebraMap R K ≫ u = q) (r : R) (hr : r ≠ 0) :
    ∃ U : Y.Opens, genericPoint Y ∈ U ∧
      ∀ (k : Type) [Field k] (y : Spec (.of k) ⟶ Y), y (IsLocalRing.closedPoint k) ∈ U →
        ∃ χ : R →+* k, χ r ≠ 0 ∧ Spec.map (CommRingCat.ofHom χ) ≫ u = y := by
  let P := Localization.Away r
  let i := Spec.algebraMap R P
  let v := i ≫ u
  have : Algebra.FiniteType ℤ R := R.fg_iff_finiteType.mp hR
  have : Algebra.FinitePresentation R P := IsLocalization.Away.finitePresentation r
  have hft : Algebra.FiniteType ℤ P :=
    Algebra.FiniteType.trans (R := ℤ) (S := R) (A := P) inferInstance inferInstance
  have : LocallyOfFinitePresentation v := by
    let d := specZIsTerminal.from Y
    have hfp : Algebra.FinitePresentation ℤ P :=
      Algebra.FinitePresentation.of_finiteType.mp hft
    have h : LocallyOfFinitePresentation (v ≫ d) := by
      rw [specZIsTerminal.hom_ext (v ≫ d) (Spec.algebraMap ℤ P)]
      exact (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap ℤ P))).mpr
        (RingHom.finitePresentation_algebraMap.mpr hfp)
    have : LocallyOfFiniteType v := locallyOfFiniteType_of_comp v d
    infer_instance
  have hunit : IsUnit (algebraMap R K r) := by
    apply isUnit_iff_ne_zero.mpr
    exact fun h => hr (Subtype.ext h)
  let j : P →+* K := IsLocalization.Away.lift r hunit
  have hji : Spec.map (CommRingCat.ofHom j) ≫ i = Spec.algebraMap R K := by
    unfold i
    rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun z : R →+* K => Spec.map (CommRingCat.ofHom z))
      (IsLocalization.Away.lift_comp r hunit)
  let a := (genericFieldSourceIso q).inv ≫ Spec.map (CommRingCat.ofHom j)
  have ha : a ≫ v = Y.fromSpecStalk (genericPoint Y) := by
    unfold a v
    rw [Category.assoc, ← Category.assoc (Spec.map _), hji, hu]
    exact (Iso.inv_comp_eq (genericFieldSourceIso q)).mpr
      (genericFieldSourceIso_hom_fromSpecStalk q).symm
  obtain ⟨U, hU, b, _, hb⟩ :=
    Scheme.exists_open_extension_fromSpecStalk v (genericPoint Y) a ha
  refine ⟨U, hU, ?_⟩
  intro k hk y hy
  have hsub : Set.range y ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
    exact hy
  let t := IsOpenImmersion.lift U.ι y hsub
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (t ≫ b)
  refine ⟨φ.hom.comp (algebraMap R P), ?_, ?_⟩
  · exact ((IsLocalization.Away.algebraMap_isUnit (S := P) r).map φ.hom).ne_zero
  · rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change (Spec.map φ ≫ i) ≫ u = y
    rw [hφ, Category.assoc]
    change (t ≫ b) ≫ v = y
    rw [Category.assoc, hb]
    exact IsOpenImmersion.lift_fac U.ι y hsub

end EtaleFundamentalGroups
