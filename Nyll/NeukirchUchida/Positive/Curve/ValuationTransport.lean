/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Multiplication
public import Nyll.NeukirchUchida.Positive.Curve.PlaceTest

/-! # Multiplicative reconstruction tested on prolongations -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- The reconstructed multiplication passes the test upstairs. -/
theorem curveMultiplication_preserves :
    PreservesPlaces (curveEquiv k l φ) (algebraMap K A) (algebraMap L B)
      (curveMultiplication k l φ) := by
  intro u x
  have hu : u.val.comap (algebraMap K A) ≠ ⊤ :=
    fun h ↦ u.property (u.val.eq_top_of_comap_eq_top h)
  obtain ⟨v, hv⟩ := curve_place k _ hu
  have hw := placeEquiv_restrict k l φ v u hv.symm
  constructor
  · change x ∈ u.val.comap (algebraMap K A) ↔
      curveMultiplication k l φ x ∈ (curveEquiv k l φ u).val.comap (algebraMap L B)
    rw [← hv, hw]
    have he := curveMultiplication_order k l φ x v
    exact ⟨fun h ↦ (placeEquiv k l φ v).mem_toValuationSubring_of_ord_nonneg
        ((v.ord_nonneg_of_mem h).trans he.ge),
      fun h ↦ v.mem_toValuationSubring_of_ord_nonneg
        (((placeEquiv k l φ v).ord_nonneg_of_mem h).trans he.le)⟩
  · rw [← principalUnit_iff_comap v _ _ hv.symm,
      ← principalUnit_iff_comap _ _ _ hw, curveMultiplication_principal]

/-- Conversely, the upstairs test singles out the reconstruction. -/
theorem eq_curveMultiplication {f : K ≃* L}
    (h : PreservesPlaces (curveEquiv k l φ) (algebraMap K A) (algebraMap L B) f) :
    f = curveMultiplication k l φ := by
  have hc (v : Place k K) : (∀ x, (placeEquiv k l φ v).ord (f x) = v.ord x) ∧
      ∀ x, (placeEquiv k l φ v).HasValue (f x) 1 ↔ v.HasValue x 1 := by
    obtain ⟨u, hu⟩ := curveAbove (A := A) k v
    exact h.compare v _ u hu (placeEquiv_restrict k l φ v u hu)
  exact (existsUnique_curveMultiplication k l φ).choose_spec.2 f
    ⟨fun x v ↦ (hc v).1 x, fun v ↦ (hc v).2⟩

end Nyll.NeukirchUchida.Positive
