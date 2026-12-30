/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilReciprocalValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilValueOrders

/-! # Pencils matched by a scaled field isomorphism -/

public section

namespace AlgebraicCurve.Divisor

open Filter AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]
  [Field G] [Algebra K G] [IsCurveOver K G]

/-- After rescaling the target function the two pole divisors give
complete pencils whose coordinate values correspond cofinitely. -/
theorem exists_matched_pencils_of_scaled_coordinate {x : F} {y : G} {P : Place K F}
    (e : Place K F ≃ Place K G)
    (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
    (hpx : P.ord x < 0) (hm : IsMinimal (K := K) x) (hy : y ≠ 0)
    (ho : ∀ v, (e v).ord y = v.ord x) (f : K → K)
    (hv : ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t))
    (σ : K ≃+* K) (c : K) (hc : c ≠ 0) (hs : ∀ᶠ t in cofinite, f t = σ t * c) :
    ∃ (D : Divisor K F) (E : Divisor K G) (x : F) (y : G) (σ : K ≃+* K),
      0 ≤ D ∧ ell D = 2 ∧ x ∈ LSpace D ∧ Transcendental K x ∧
      0 ≤ E ∧ ell E = 2 ∧ y ∈ LSpace E ∧ Transcendental K y ∧
      CofiniteValueCorrespondence σ.toRingHom e x y := by
  let z := y / algebraMap K G c
  have hz (w : Place K F) : (e w).ord z = w.ord x := by
    have hnc : algebraMap K G c ≠ 0 := (map_ne_zero (algebraMap K G)).mpr hc
    unfold z
    rw [div_eq_mul_inv, Place.ord_mul _ hy (inv_ne_zero hnc), Place.ord_inv,
      Place.ord_algebraMap, neg_zero, add_zero, ho]
  obtain ⟨B, hb, hℓ⟩ := hm
  have hb' (w : Place K G) : Finsupp.domCongr e B w = max 0 (-w.ord z) := by
    obtain ⟨v, rfl⟩ := e.surjective w
    change B (e.symm (e v)) = _
    rw [e.symm_apply_apply, hb, hz]
  exact ⟨B, Finsupp.domCongr e B, x, z, σ,
    pole_divisor_nonneg hb, hℓ, mem_lSpace_pole_divisor hb,
    P.transcendental_of_ord_ne_zero hpx.ne,
    pole_divisor_nonneg hb', (ell_domCongr e he P B).trans hℓ, mem_lSpace_pole_divisor hb',
    (e P).transcendental_of_ord_ne_zero ((hz P).trans_lt hpx).ne,
    cofinite_values_of_scaled_coordinate e hpx f hv σ c hc hs⟩

end AlgebraicCurve.Divisor
