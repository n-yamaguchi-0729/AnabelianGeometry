/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.DoublePencilPoles

/-!
# Matching functions of a complete double pencil

A corresponding principal divisor supplies a target coordinate with
the same orders. At a further point one may normalize its nonzero
finite value without changing any of these orders.
-/

public section

namespace AlgebraicCurve.DoublePencil

open Divisor

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
  {e : Place K F ≃ Place K G} {x : F} {y : G} {p q v : Place K F}

theorem pair_domCongr (e : Place K F ≃ Place K G) (p q : Place K F) :
    Finsupp.domCongr e (pair p q) = pair (e p) (e q) := by
  rw [pair, pair, map_add, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_single, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

theorem SplitPoles.transport (h : SplitPoles x p q)
    (ho : ∀ v, (e v).ord y = v.ord x) : SplitPoles y (e p) (e q) := by
  refine ⟨e.injective.ne h.1, ?_⟩
  intro w
  obtain ⟨u, rfl⟩ := e.surjective w
  rw [ho, ← pair_domCongr]
  change pair p q (e.symm (e u)) = _
  rw [e.symm_apply_apply, h.2]

/-- At the zero value the order comparison itself suffices. -/
theorem hasValue_zero_of_orders (hx : x ≠ 0) (h : v.HasValue x 0)
    (ho : (e v).ord y = v.ord x) : (e v).HasValue y 0 := by
  rw [Place.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, Place.vanishesAt_iff] at h ⊢
  exact Or.inr (ho.symm ▸ h.resolve_left hx)

variable [IsAlgClosed K] [IsCurveOver K F]

theorem exists_normalize_at_unit (h : v.ord x = 0) (hx : x ≠ 0) :
    ∃ z : F, v.HasValue z 1 ∧ ∀ w : Place K F, w.ord z = w.ord x := by
  have hr := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  obtain ⟨a, ha, hu⟩ := v.exists_hasValue_of_surjective hr (v.mem_of_ord_nonneg hx h.ge)
  have han := hu (v.isUnit_mk_of_ord_eq_zero hx h)
  refine ⟨a⁻¹ • x, ?_, fun w => ?_⟩
  · simpa only [inv_mul_cancel₀ han] using ha.smul a⁻¹
  · have hn := (v.hasValue_algebraMap a⁻¹).ne_zero (inv_ne_zero han)
    rw [Algebra.smul_def, w.ord_mul hn hx, w.ord_algebraMap, zero_add]

omit [IsAlgClosed K] in
/-- The principal divisor correspondence supplies a nonzero rational function. -/
theorem exists_matching_orders
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal) (hx : x ≠ 0) :
    ∃ y : G, y ≠ 0 ∧ ∀ v, (e v).ord y = v.ord x := by
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨A, hA, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) x hx
  obtain ⟨y, hy, hB⟩ := (hpr A).mpr ⟨x, hx, hA⟩
  refine ⟨y, hy, fun w => ?_⟩
  rw [← hB]
  change A (e.symm (e w)) = _
  rw [e.symm_apply_apply, hA]

variable [IsCurveOver K G]

/-- Match the divisor and normalize the target value at a chosen point. -/
theorem exists_matching_normalization
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (h : v.HasValue x 1) :
    ∃ y : G, (e v).HasValue y 1 ∧ ∀ w, (e w).ord y = w.ord x := by
  obtain ⟨y, hy, ho⟩ := exists_matching_orders hpr (h.ne_zero one_ne_zero)
  obtain ⟨z, hz, he⟩ := exists_normalize_at_unit ((ho v).trans (h.ord_eq_zero one_ne_zero)) hy
  exact ⟨z, hz, fun w => (he _).trans (ho _)⟩

end AlgebraicCurve.DoublePencil
