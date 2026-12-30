/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilDeckTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilFiniteValues
public import Nyll.AnabelianGeometry.FunctionField.MinimalPencils

/-! # The permutation of scalars induced by a complete pencil -/

public section

namespace AlgebraicCurve.Divisor

open AnabelianGeometry.FunctionField

variable {K F G : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]
  {D : Divisor K F} {x : F} {p : Place K F}

/-- A pole divisor of a minimal function has no base point. -/
theorem ell_sub_point_of_pole_pencil (hx : x ≠ 0)
    (hd : ∀ v, D v = max 0 (-v.ord x)) (he : ell D = 2) (v : Place K F) :
    ell (D - Finsupp.single v 1) = 1 := by
  have hD := pole_divisor_nonneg hd
  have ha : ∃ E ∈ completeLinearSystem D, E v = 0 := by
    by_cases hv : 0 ≤ v.ord x
    · refine ⟨D, ⟨hD, ?_⟩, by rw [hd]; omega⟩
      rw [sub_self]
      exact mem_principal.mp (AddSubgroup.zero_mem _)
    · refine ⟨divOf x + D, ⟨?_, ?_⟩, ?_⟩
      · intro w
        rw [zero_apply, add_apply, divOf_coeff, hd]
        omega
      · rw [add_sub_cancel_right]
        exact mem_principal.mp (divOf_mem_principal hx)
      · rw [add_apply, divOf_coeff, hd]
        omega
  obtain ⟨E, hm, hv⟩ := ha
  have hi := ell_sub_point_lt_of_avoids v hm hv
  have hlo := ell_le_ell_sub_single_add_deg D v
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at hlo
  omega

/-- A coordinate with a pole takes a value at every nonpole. -/
theorem exists_value_of_no_pole {v : Place K F} (hv : ¬ v.ord x < 0) :
    ∃ a : K, v.HasValue x a := by
  obtain ⟨a, ha, -⟩ := v.exists_hasValue_of_surjective
    (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v))
    (v.mem_toValuationSubring_of_ord_nonneg (le_of_not_gt hv))
  exact ⟨a, ha⟩

variable [Field G] [Algebra K G] [IsCurveOver K G]
  {y : G} (e : Place K F ≃ Place K G)

/-- Two functions with corresponding orders and the same fiber partition
induce a permutation of the affine coordinate values. -/
theorem exists_scalar_equiv_of_pencil_partition (hp : p.ord x < 0)
    (ho : ∀ v, (e v).ord y = v.ord x)
    (hf : ∀ v w, Place.SamePencilFiber y (e v) (e w) ↔ Place.SamePencilFiber x v w) :
    ∃ f : K ≃ K, ∀ (v : Place K F) (t : K), v.HasValue x t → (e v).HasValue y (f t) := by
  have h (a : K) : ∃ b : K, ∀ v : Place K F, v.HasValue x a → (e v).HasValue y b := by
    obtain ⟨v, hv⟩ := Place.exists_hasValue_of_pole hp a
    obtain ⟨b, hb⟩ := exists_value_of_no_pole
      (show ¬ (e v).ord y < 0 from not_lt.mpr ((ho v).symm ▸ v.ord_nonneg_of_mem hv.mem))
    exact ⟨b, fun w hw => (Place.samePencilFiber_iff_of_value hb).mp
      ((hf v w).mpr ((Place.samePencilFiber_iff_of_value hv).mpr hw))⟩
  choose f h using h
  have hi : Function.Injective f := by
    intro a b hab
    obtain ⟨v, hv⟩ := Place.exists_hasValue_of_pole hp a
    obtain ⟨w, hw⟩ := Place.exists_hasValue_of_pole hp b
    have hm := (Place.samePencilFiber_iff_of_value (h a v hv) (w := e w)).mpr
      (hab.symm ▸ h b w hw)
    exact ((Place.samePencilFiber_iff_of_value hv).mp ((hf v w).mp hm)).unique hw
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨w, hw⟩ := Place.exists_hasValue_of_pole ((ho p).trans_lt hp) b
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨a, ha⟩ := exists_value_of_no_pole
      (show ¬ v.ord x < 0 from not_lt.mpr ((ho v) ▸ (e v).ord_nonneg_of_mem hw.mem))
    exact ⟨a, (h a v ha).unique hw⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun v t => h t v⟩

end AlgebraicCurve.Divisor
