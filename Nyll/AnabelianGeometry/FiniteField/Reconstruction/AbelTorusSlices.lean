/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusHyperplane
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusPrincipal
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusSections
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilMatchingOrders

/-! # Matching the hyperplane sections of the two boundary tori -/

public section

universe u

namespace AlgebraicCurve.Modulus

open Divisor

variable {K F G : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Field G] [Algebra K G] [IsCurveOver K G] {r : ℕ}
  {A : Type*} [CommGroup A] {q p : (Fin r → Kˣ) →* A}
  {P : Fin r → Place K F} {Q : Fin r → Place K G} {e : Place K F ≃ Place K G}
  {D : Divisor K F} {E : Divisor K G} {l m : (Fin r → K) →ₗ[K] K}

/-- Every function which is a unit at each mark has a tuple of unit residues. -/
theorem exists_boundary_units {f : F} (hf : f ≠ 0) (h : ∀ i, (P i).ord f = 0) :
    ∃ z : Fin r → Kˣ, ∀ i, (P i).HasValue f (z i : K) := by
  have hu (i) : ∃ a : Kˣ, (P i).HasValue f (a : K) := by
    let v := P i
    have hr := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
    obtain ⟨a, ha, hu⟩ := v.exists_hasValue_of_surjective hr (v.mem_of_ord_nonneg hf (h i).ge)
    exact ⟨Units.mk0 a (hu (v.isUnit_mk_of_ord_eq_zero hf (h i))), ha⟩
  choose z hz using hu
  exact ⟨z, hz⟩

private theorem BoundaryTransport.slice_subset (ht : BoundaryTransport e P Q q p)
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hQ : ∀ i, Q i = e (P i)) (i₀ : Fin r) (hd : ∀ i, D (P i) = 0)
    (he : E = Finsupp.domCongr e D) (hl : BoundaryForm P D l) (hm : BoundaryForm Q E m) :
    torusSlice q l ⊆ torusSlice p m := by
  subst E
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨f, hv⟩ := (hl _).mp hz
  have hf (i) : (P i).HasValue f.val (z i : K) := (hv i) ▸ boundary_value (hd i) f
  have hn := (hf i₀).ne_zero (z i₀).ne_zero
  obtain ⟨g, hg, ho⟩ := DoublePencil.exists_matching_orders hpr hn
  have hg' : g ∈ LSpace (Finsupp.domCongr e D) := by
    refine mem_lSpace_iff_ord.mpr (.inr fun w => ?_)
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [ho, show Finsupp.domCongr e D (e v) = D v from congrArg D (e.symm_apply_apply v)]
    exact (mem_lSpace_iff_ord.mp f.property).resolve_left hn v
  have hu (i) : (Q i).ord g = 0 := by
    rw [hQ, ho]
    exact (hf i).ord_eq_zero (z i).ne_zero
  obtain ⟨y, hy⟩ := exists_boundary_units hg hu
  refine ⟨y, (ht f.val g z y hn hg ho hf hy).symm, (hm _).mpr ⟨⟨g, hg'⟩, fun i => ?_⟩⟩
  have hq : Finsupp.domCongr e D (Q i) = 0 := by
    rw [hQ]
    exact (congrArg D (e.symm_apply_apply (P i))).trans (hd i)
  exact (boundary_value hq ⟨g, hg'⟩).unique (hy i)

/-- Only ratios of sections which are units along the boundary are needed
to match the two hyperplane sections. -/
theorem BoundaryTransport.slice_eq (ht : BoundaryTransport e P Q q p)
    (hpr : ∀ B : Divisor K F, IsPrincipal (Finsupp.domCongr e B) ↔ B.IsPrincipal)
    (hQ : ∀ i, Q i = e (P i)) (i₀ : Fin r) (hd : ∀ i, D (P i) = 0)
    (hl : BoundaryForm P D l) (hm : BoundaryForm Q (Finsupp.domCongr e D) m) :
    torusSlice q l = torusSlice p m := by
  refine Set.Subset.antisymm (ht.slice_subset hpr hQ i₀ hd rfl hl hm)
    (ht.symm.slice_subset ?_ ?_ i₀ ?_ ?_ hm hl)
  · intro B
    obtain ⟨C, rfl⟩ := (Finsupp.domCongr e).surjective B
    rw [← Finsupp.domCongr_symm, AddEquiv.symm_apply_apply, hpr]
  · intro i
    rw [hQ, e.symm_apply_apply]
  · intro i
    rw [hQ]
    exact (congrArg D (e.symm_apply_apply (P i))).trans (hd i)
  · rw [← Finsupp.domCongr_symm, AddEquiv.symm_apply_apply]

end AlgebraicCurve.Modulus
