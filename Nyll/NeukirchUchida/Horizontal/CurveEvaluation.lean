/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Evaluation of the section pairing

Choose finitely many ordinary places separating the bounded functions.
The scalar pairings obtained by evaluation factor as squares of linear
forms, including at places where the twisting function has a zero or pole.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open AlgebraicCurve

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]

/-- A product pairing in a bounded space factors after evaluation at an
ordinary place. -/
theorem factor_section_evaluation {V W : Submodule k F} {a : F}
    (hm : ∀ x y : W, a * x.val * y.val ∈ V) (l : V →ₗ[k] k)
    (hl : ∀ x y z t : V, x.val * y.val = z.val * t.val → l x * l y = l z * l t) :
    ∃ g : W →ₗ[k] k, ∀ x y : W, l ⟨_, hm x y⟩ = g x * g y := by
  let B (x : W) : W →ₗ[k] k :=
    l.comp (((LinearMap.mulLeft k (a * x.val)).comp W.subtype).codRestrict V (hm x))
  have hq (x y z : W) : B x y * B x z = B x x * B y z :=
    hl ⟨_, hm x y⟩ ⟨_, hm x z⟩ ⟨_, hm x x⟩ ⟨_, hm y z⟩ (by dsimp; ring)
  by_cases hn : ∃ x, B x x ≠ 0
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (B x x) (by decide : 0 < 2)
    refine ⟨b⁻¹ • B x, fun y z ↦ ?_⟩
    change B y z = b⁻¹ * B x y * (b⁻¹ * B x z)
    rw [mul_mul_mul_comm, ← sq, inv_pow, hb, hq, inv_mul_cancel_left₀ hx]
  push Not at hn
  refine ⟨0, fun x y ↦ ?_⟩
  change B x y = 0 * 0
  have hz := hq x y y
  rw [hn x, zero_mul] at hz
  rw [zero_mul]
  exact mul_self_eq_zero.mp hz

variable [IsCurveOver k F]

omit [IsAlgClosed k] [IsCurveOver k F] in
private theorem regular_at {D : Divisor k F} {v : Place k F} (hv : D v = 0)
    (x : LSpace D) : x.val ∈ v.toValuationSubring := by
  apply v.mem_iff_adicValuation_le_one.mpr
  simpa only [hv, WithZero.exp_zero] using mem_lSpace_iff.mp x.property v

private theorem rational_at (v : Place k F) : v.IsRational :=
  v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)

private noncomputable def eval_section {D : Divisor k F} (v : Place k F) (hv : D v = 0) :
    LSpace D →ₗ[k] k where
  toFun x := v.evalAt x.val
  map_add' x y := v.evalAt_add_of_mem (rational_at v) (regular_at hv x) (regular_at hv y)
  map_smul' c x := v.evalAt_smul_of_mem (rational_at v) c (regular_at hv x)

/-- Finitely many evaluations separate a bounded space and respect all
equalities of products of pairs of its elements. -/
theorem finite_evaluations [Nonempty (Place k F)] (D : Divisor k F)
    [FiniteDimensional k (LSpace D)] :
    ∃ s : Finset (LSpace D →ₗ[k] k),
      (∀ x : LSpace D, (∀ l ∈ s, l x = 0) → x = 0) ∧
      ∀ l ∈ s, ∀ x y z t : LSpace D, x.val * y.val = z.val * t.val →
        l x * l y = l z * l t := by
  classical
  let T := Set.range fun v : {v : Place k F // D v = 0} ↦ eval_section v.val v.property
  obtain ⟨s, hs, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn k T
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    have hk : Submodule.span k T ≤ LinearMap.ker (Module.Dual.eval k (LSpace D) x) := by
      rw [← hspan]
      exact Submodule.span_le.mpr fun l hl ↦ hx l hl
    apply Subtype.ext
    by_contra hn
    have : Infinite (Place k F) := IsCurveOver.infinite_places (Classical.arbitrary _)
    have hfin := D.support.finite_toSet.union
      (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := k) x.val)
    refine Set.infinite_univ (hfin.subset fun v _ ↦ ?_)
    by_cases hv : D v = 0
    · right
      intro hzero
      have hl : eval_section v hv ∈ T := ⟨⟨v, hv⟩, rfl⟩
      exact v.evalAt_ne_zero (rational_at v) hn hzero (hk (Submodule.subset_span hl))
    exact Or.inl (Finsupp.mem_support_iff.mpr hv)
  intro l hl x y z t he
  obtain ⟨⟨v, hv⟩, rfl⟩ := hs hl
  change v.evalAt x.val * v.evalAt y.val = v.evalAt z.val * v.evalAt t.val
  rw [← v.evalAt_mul (rational_at v) (regular_at hv x) (regular_at hv y), he,
    v.evalAt_mul (rational_at v) (regular_at hv z) (regular_at hv t)]

end Nyll.NeukirchUchida.Horizontal
