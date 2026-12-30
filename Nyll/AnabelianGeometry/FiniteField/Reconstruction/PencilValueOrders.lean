/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CompletePencilValues

/-! # Explicit orders of all finite fibers of corresponding pencil coordinates -/

public section

namespace AlgebraicCurve.Divisor

open AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] {p : Place K F} {x : F}

/-- Remove the common base locus of a pencil by retaining exactly the poles
of a nonconstant coordinate. -/
theorem minimal_of_pencil_pole (hp : p.ord x < 0) {D : Divisor K F}
    (hD : 0 ≤ D) (he : ell D = 2) (hx : x ∈ LSpace D) : IsMinimal (K := K) x := by
  have hc := constantsAreBase_of_deg_eq_one p (IsCurveOver.deg_eq_one_of_isAlgClosed p)
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
    rw [hc]
    infer_instance
  apply isMinimal_of_mem_ell_eq_two hc hD he hx
  rintro ⟨a, rfl⟩
  rw [p.ord_algebraMap] at hp
  exact lt_irrefl _ hp

variable [Field G] [Algebra K G] [IsCurveOver K G] {y : G}
  (e : Place K F ≃ Place K G)
  (hpr : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
  (hp : p.ord x < 0) (hm : IsMinimal (K := K) x) (ho : ∀ v, (e v).ord y = v.ord x)

include hpr hp hm ho

private theorem exists_pole_transport :
    ∃ D : Divisor K F, 0 ≤ D ∧ x ∈ LSpace D ∧ y ∈ LSpace (Finsupp.domCongr e D) ∧
      ∀ w, ell (Finsupp.domCongr e D - Finsupp.single w 1) = 1 := by
  obtain ⟨D, hd, he⟩ := hm
  have hd' (w) : Finsupp.domCongr e D w = max 0 (-w.ord y) := by
    obtain ⟨v, rfl⟩ := e.surjective w
    change D (e.symm (e v)) = _
    rw [e.symm_apply_apply, hd, ho]
  have hy : y ≠ 0 := by
    have h := (ho p).trans_lt hp
    intro hn
    rw [hn, Place.ord_zero] at h
    exact lt_irrefl _ h
  exact ⟨D, pole_divisor_nonneg hd, mem_lSpace_pole_divisor hd, mem_lSpace_pole_divisor hd',
    ell_sub_point_of_pole_pencil hy hd' ((ell_domCongr e hpr p D).trans he)⟩

/-- The affine coordinates on corresponding complete pencils are related by a
permutation of the field taking each finite value to the corresponding one. -/
theorem exists_coordinate_equiv_of_minimal :
    ∃ f : K ≃ K, ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t) := by
  obtain ⟨D, hD, hx, hy, hℓ⟩ := exists_pole_transport e hpr hp hm ho
  exact exists_scalar_equiv_of_pencil_partition e hp ho
    (Place.samePencilFiber_iff_of_complete hpr hD hℓ hx hy
      (p.transcendental_of_ord_ne_zero hp.ne)
      ((e p).transcendental_of_ord_ne_zero ((ho p).trans_lt hp).ne) ho)

/-- Equality of each finite fiber includes its full multiplicity at every place. -/
theorem ord_sub_value_of_minimal (f : K → K)
    (hv : ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t))
    (t : K) (w : Place K F) :
    (e w).ord (y - algebraMap K G (f t)) = w.ord (x - algebraMap K F t) := by
  obtain ⟨D, hD, hx, hy, hℓ⟩ := exists_pole_transport e hpr hp hm ho
  obtain ⟨v, ha⟩ := Place.exists_hasValue_of_pole hp t
  refine ord_sub_value_of_complete_pencil e hpr hD hℓ hx hy ?_ ?_ ha (hv v t ha) w
  · intro h
    rw [h, p.ord_algebraMap] at hp
    exact lt_irrefl _ hp
  · intro h
    have h' := (ho p).trans_lt hp
    rw [h, (e p).ord_algebraMap] at h'
    exact lt_irrefl _ h'

end AlgebraicCurve.Divisor
