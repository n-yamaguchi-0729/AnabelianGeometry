/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-! # Weighted evaluations and their kernels -/

public section

namespace AlgebraicCurve

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [IsCurveOver k F]

namespace LSpace

variable {D : Divisor k F} {v : Place k F} {t : F} (ht : t ≠ 0 ∧ v.ord t = D v)

include ht in
theorem weightedValue (p : LSpace D) : v.HasValue (t * p.val) (v.evalAt (t * p.val)) := by
  have mem : t * p.val ∈ v.toValuationSubring := by
    apply v.integral_iff_order.mpr
    have bound := (mem_riemannRochSpace_iff.mp p.property v)
    by_cases h : p.val = 0
    · rw [h, mul_zero, v.ord_zero]
    have le := bound.resolve_left h
    rw [v.ord_mul ht.1 h, ht.2]
    omega
  have rational := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  exact ⟨mem, (v.algebraMap_evalAt rational mem).symm⟩

/-- Evaluate a section after multiplying by the chosen local weight. -/
@[expose] noncomputable def weightedEval (ht : t ≠ 0 ∧ v.ord t = D v) : LSpace D →ₗ[k] k where
  toFun p := v.evalAt (t * p.val)
  map_add' p q := (weightedValue ht (p + q)).unique (by
    rw [Submodule.coe_add, mul_add]
    exact (weightedValue ht p).add (weightedValue ht q))
  map_smul' c p := (weightedValue ht (c • p)).unique (by
    rw [SetLike.val_smul, mul_smul_comm]
    exact (weightedValue ht p).smul c)

theorem eval_kernel (p : LSpace D) :
    weightedEval ht p = 0 ↔ p.val ∈ LSpace (D - Finsupp.single v 1) := by
  have val : weightedEval ht p = 0 ↔ v.HasValue (t * p.val) 0 :=
    ⟨fun h => h ▸ (show v.HasValue (t * p.val) (weightedEval ht p) from weightedValue ht p),
      fun h => (weightedValue ht p).unique h⟩
  rw [val, v.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, v.vanishesAt_iff]
  by_cases h : p.val = 0
  · rw [h, mul_zero]
    exact iff_of_true (.inl rfl) (Submodule.zero_mem _)
  rw [or_iff_right (mul_ne_zero ht.1 h), v.ord_mul ht.1 h, ht.2]
  constructor
  · intro pos
    apply mem_riemannRochSpace_iff.mpr
    intro w
    rcases eq_or_ne w v with rfl | ne
    · right
      rw [sub_apply, Finsupp.single_eq_same]
      omega
    rw [sub_apply, Finsupp.single_eq_of_ne ne, sub_zero]
    exact mem_riemannRochSpace_iff.mp p.property w
  · intro hp
    have b := (mem_riemannRochSpace_iff.mp hp v).resolve_left h
    rw [sub_apply, Finsupp.single_eq_same] at b
    omega

end LSpace

theorem exists_mem_riemannRochSpace_forall_hasValue_mul_of_exists_not_mem
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurveOver k F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Divisor k F) (v : ι → Place k F) (hv : Function.Injective v) (t : ι → F)
    (ht : ∀ i, t i ≠ 0 ∧ (v i).ord (t i) = E (v i))
    (hstep : ∀ i, ∃ g ∈ riemannRochSpace (E - ∑ j ∈ Finset.univ.erase i, Finsupp.single (v j) 1),
      g ∉ riemannRochSpace (E - ∑ j, Finsupp.single (v j) 1))
    (c : ι → k) :
    ∃ p ∈ riemannRochSpace E, ∀ i, (v i).HasValue (t i * p) (c i) := by
  let ev (i : ι) := LSpace.weightedEval (D := E) (v := v i) (ht i)
  let S (s : Finset ι) : Divisor k F := ∑ j ∈ s, Finsupp.single (v j) 1
  have bound {s : Finset ι} {j : ι} (hj : j ∈ s) : Finsupp.single (v j) 1 ≤ S s :=
    Finset.single_le_sum (f := fun l => Finsupp.single (v l) (1 : ℤ))
      (fun _ _ => Finsupp.single_nonneg.mpr zero_le_one) hj
  have basis (i : ι) : ∃ p : LSpace E, ev i p ≠ 0 ∧ ∀ j ≠ i, ev j p = 0 := by
    obtain ⟨x, hx, out⟩ := hstep i
    let s := Finset.univ.erase i
    have nn : 0 ≤ S s := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
    let p : LSpace E := ⟨x, lSpace_mono (sub_le_self E nn) hx⟩
    refine ⟨p, fun eq => out ?_, fun j ne => (LSpace.eval_kernel (ht j) p).mpr ?_⟩
    · have drop := (LSpace.eval_kernel (ht i) p).mp eq
      have split : S Finset.univ = S s + Finsupp.single (v i) 1 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      change x ∈ LSpace (E - S Finset.univ)
      rw [split]
      apply mem_riemannRochSpace_iff.mpr
      intro w
      rw [sub_apply, add_apply]
      by_cases hw : w = v i
      · subst w
        have z : S s (v i) = 0 := by
          unfold S
          rw [sum_apply]
          exact Finset.sum_eq_zero fun j hj =>
            Finsupp.single_eq_of_ne (fun e => (Finset.mem_erase.mp hj).1 (hv e.symm))
        rw [z, zero_add, ← sub_apply]
        exact mem_riemannRochSpace_iff.mp drop _
      rw [Finsupp.single_eq_of_ne hw, add_zero, ← sub_apply]
      exact mem_riemannRochSpace_iff.mp hx _
    · exact lSpace_mono (sub_le_sub_left (bound (Finset.mem_erase.mpr
        ⟨ne, Finset.mem_univ j⟩ : j ∈ s)) _) hx
  choose p nz off using basis
  let x : LSpace E := ∑ i, (c i / ev i (p i)) • p i
  refine ⟨x.val, x.property, fun i => ?_⟩
  have eq : ev i x = c i := by
    unfold x
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (nz i)]
    · intro j _ ne
      rw [map_smul, off j i ne.symm, smul_zero]
    · exact fun absent => (absent (Finset.mem_univ _)).elim
  rw [← eq]
  exact LSpace.weightedValue (ht i) x

end AlgebraicCurve
