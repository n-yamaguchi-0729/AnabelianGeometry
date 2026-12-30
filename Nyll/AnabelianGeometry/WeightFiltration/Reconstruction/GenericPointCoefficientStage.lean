/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldBoundarySections
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.EssentialFiniteness

/-! # A finite-type coefficient stage carrying the auxiliary generic mark -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AnabelianGeometry.WeightFiltration

/-- Enlarge a prescribed finite-type coefficient ring within an essentially
finite-type field until its field of fractions is exactly that field. -/
theorem exists_coefficient_stage_of_essFiniteType
    {K : Type} [Field K] [Algebra.EssFiniteType ℤ K]
    (R : Subalgebra ℤ K) (hR : R.FG) :
    ∃ S : Subalgebra ℤ K, R ≤ S ∧ S.FG ∧ IsFractionRing S K := by
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff ℤ K).mp inferInstance
  let S := R ⊔ Algebra.adjoin ℤ (σ : Set K)
  have hle : Algebra.adjoin ℤ (σ : Set K) ≤ S := le_sup_right
  refine ⟨S, le_sup_left, hR.sup (Subalgebra.fg_adjoin_finset σ), ?_⟩
  apply IsFractionRing.of_field
  intro z
  obtain ⟨t, ht, hunit, hzt⟩ := hσ z
  exact ⟨⟨z * t, hle hzt⟩, ⟨t, hle ht⟩, (mul_div_cancel_right₀ z hunit.ne_zero).symm⟩

/-- A finite family of points on the same fibre spreads over one coefficient
ring. The original scalar homomorphism factors through this ring, even
when the family is empty. -/
theorem exists_simultaneous_point_coefficientStage
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℤ K]
    {T : Type} [CommRing T] [Algebra.FiniteType ℤ T]
    {Y : Scheme} (d : Y ⟶ Spec (.of T)) [LocallyOfFinitePresentation d]
    (ρ : T →+* K) {I : Type*} [Finite I] (q : I → (Spec (.of K) ⟶ Y))
    (hq : ∀ i, q i ≫ d = Spec.map (CommRingCat.ofHom ρ)) :
    ∃ R : Subalgebra ℤ K, R.FG ∧ IsFractionRing R K ∧
      ∃ (ψ : T →+* R) (u : I → (Spec (.of R) ⟶ Y)),
        (algebraMap R K).comp ψ = ρ ∧
        (∀ i, u i ≫ d = Spec.map (CommRingCat.ofHom ψ)) ∧
        ∀ i, Spec.algebraMap R K ≫ u i = q i := by
  let B : Subalgebra ℤ K := ⊥
  let e : B ≃ₐ[ℤ] ℤ := Algebra.botEquivOfInjective
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let J := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  let b : Spec (.of ℤ) ⟶ Spec (.of B) := J.hom
  have : IsIso b := inferInstanceAs (IsIso J.hom)
  let a := Spec.algebraMap ℤ T
  have hfp : Algebra.FinitePresentation ℤ T :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : LocallyOfFinitePresentation a :=
    (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap ℤ T))).mpr
      (RingHom.finitePresentation_algebraMap.mpr hfp)
  have hb (i : I) : q i ≫ (d ≫ a) ≫ b = Spec.map (CommRingCat.ofHom B.val.toRingHom) := by
    rw [← Category.assoc, specZIsTerminal.hom_ext (q i ≫ d ≫ a) (Spec.algebraMap ℤ K)]
    change Spec.map (CommRingCat.ofHom (algebraMap ℤ K)) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => congrArg Subtype.val (e.symm_apply_apply z)
  obtain ⟨R₀, _, hR₀, g, _, hg⟩ :=
    exists_fg_subalgebra_boundaryPoints B Subalgebra.fg_bot ((d ≫ a) ≫ b) q hb
  let r := ρ.toIntAlgHom
  have hr : r.range.FG := r.range.fg_iff_finiteType.mpr
    (Algebra.FiniteType.of_surjective r.rangeRestrict r.rangeRestrict_surjective)
  obtain ⟨R, hle, hR, hfrac⟩ :=
    exists_coefficient_stage_of_essFiniteType (R₀ ⊔ r.range) (hR₀.sup hr)
  have hρ : r.range ≤ R := le_sup_right.trans hle
  let ψ := ((Subalgebra.inclusion hρ).comp r.rangeRestrict).toRingHom
  let f := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
    (show R₀ ≤ R from le_sup_left.trans hle)).toRingHom)
  let u (i : I) := f ≫ g i
  have he : Spec.algebraMap R K ≫ f = Spec.map (CommRingCat.ofHom R₀.val.toRingHom) := by
    unfold f
    rw [Spec.algebraMap, ← Spec.map_comp]
    rfl
  have hu (i : I) : Spec.algebraMap R K ≫ u i = q i := by
    unfold u
    rw [← Category.assoc, he]
    exact hg i
  refine ⟨R, hR, hfrac, ψ, u, rfl, ?_, hu⟩
  intro i
  obtain ⟨v, hv⟩ := Spec.map_surjective (u i ≫ d)
  have hcomp : Spec.algebraMap R K ≫ Spec.map v = Spec.map (CommRingCat.ofHom ρ) := by
    rw [hv, ← Category.assoc, hu, hq]
  rw [Spec.algebraMap, ← Spec.map_comp] at hcomp
  rw [← hv]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact IsFractionRing.injective R K (ConcreteCategory.congr_hom (Spec.map_injective hcomp) x)

/-- The marked point of a model of finite presentation over the integers
spreads along a finite-type subring of its field of definition. -/
theorem exists_genericPoint_coefficientStage
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℤ K]
    {T : Type} [CommRing T] [Algebra.FiniteType ℤ T]
    {Y : Scheme} (d : Y ⟶ Spec (.of T)) [LocallyOfFinitePresentation d]
    (q : Spec (.of K) ⟶ Y) :
    ∃ R : Subalgebra ℤ K, R.FG ∧ IsFractionRing R K ∧
      ∃ (ψ : T →+* R) (u : Spec (.of R) ⟶ Y),
        u ≫ d = Spec.map (CommRingCat.ofHom ψ) ∧ Spec.algebraMap R K ≫ u = q := by
  obtain ⟨v, hv⟩ := Spec.map_surjective (q ≫ d)
  obtain ⟨R, hR, hfrac, ψ, u, _, hu, hq⟩ :=
    exists_simultaneous_point_coefficientStage d v.hom (fun _ : Unit => q) (fun _ => hv.symm)
  exact ⟨R, hR, hfrac, ψ, u (), hu (), hq ()⟩

end AnabelianGeometry.WeightFiltration
