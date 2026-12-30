/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceHasValueMul
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd
public import Nyll.AlgebraicCurves.Differentials.Local.Order

/-! # Compatible local evaluations of Riemann–Roch sections -/

@[expose] public section

namespace AlgebraicCurve.LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The local parameter to the divisor coefficient gives a nonzero frame of exact order. -/
theorem local_weight (D : Divisor K F) (v : Place K F) :
    v.uniformizer ^ D v ≠ 0 ∧ v.ord (v.uniformizer ^ D v) = D v := by
  refine ⟨zpow_ne_zero _ v.uniformizer_ne_zero, ?_⟩
  rw [v.ord_zpow, v.ord_uniformizer, mul_one]

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Evaluate with the frame given by the chosen local parameter. Its
integer powers are compatible with all tensor products of divisors. -/
noncomputable def evalAtPoint (D : Divisor K F) (v : Place K F) : LSpace D →ₗ[K] K :=
  weightedEval (local_weight D v)

/-- The evaluation is the actual residue of the weighted function. -/
theorem evalAtPoint_value {D : Divisor K F} (v : Place K F) (f : LSpace D) :
    v.HasValue (v.uniformizer ^ D v * f.val) (evalAtPoint D v f) :=
  weightedValue (local_weight D v) f

/-- Evaluation vanishes exactly when the section remains in the space
after imposing the point condition. -/
theorem evalAtPoint_zero_iff {D : Divisor K F} (v : Place K F) (f : LSpace D) :
    evalAtPoint D v f = 0 ↔ f.val ∈ LSpace (D - Finsupp.single v 1) :=
  eval_kernel (local_weight D v) f

/-- Evaluation is unchanged by modifying the divisor away from the
observation point. -/
theorem evalAtPoint_eq_of_coeff {D E : Divisor K F} {v : Place K F} (h : D v = E v)
    {f g : F} (hf : f ∈ LSpace D) (hg : g ∈ LSpace E) (he : f = g) :
    evalAtPoint D v ⟨f, hf⟩ = evalAtPoint E v ⟨g, hg⟩ := by
  apply (evalAtPoint_value v (⟨f, hf⟩ : LSpace D)).unique
  change v.HasValue (v.uniformizer ^ D v * f) _
  rw [h, he]
  exact evalAtPoint_value v (⟨g, hg⟩ : LSpace E)

/-- The product formula also holds when the two divisor bounds are
only known to add up at the point of evaluation. -/
theorem evalAtPoint_mul {D E H : Divisor K F} (v : Place K F) (h : H v = D v + E v)
    (f : LSpace D) (g : LSpace E) (hfg : f.val * g.val ∈ LSpace H) :
    evalAtPoint H v ⟨f.val * g.val, hfg⟩ = evalAtPoint D v f * evalAtPoint E v g := by
  apply (evalAtPoint_value v (⟨f.val * g.val, hfg⟩ : LSpace H)).unique
  change v.HasValue (v.uniformizer ^ H v * (f.val * g.val)) _
  rw [h, zpow_add₀ v.uniformizer_ne_zero, mul_mul_mul_comm]
  exact (evalAtPoint_value v f).mul (evalAtPoint_value v g)

/-- The product of sections specializes multiplicatively. -/
theorem evalAtPoint_mul_add {D E : Divisor K F} (v : Place K F)
    (f : LSpace D) (g : LSpace E) :
    evalAtPoint (D + E) v ⟨f.val * g.val, mul_mem_lSpace_add f.property g.property⟩ =
      evalAtPoint D v f * evalAtPoint E v g :=
  evalAtPoint_mul v (add_apply _ _ _) f g _

/-- If a point lowers the section dimension, one can normalize a
section by its value there, even at a point of the divisor support. -/
theorem exists_evalAtPoint_one_of_drop (D : Divisor K F) (v : Place K F)
    (h : ell (D - Finsupp.single v 1) < ell D) :
    ∃ f : LSpace D, evalAtPoint D v f = 1 := by
  have hex : ∃ f : LSpace D, evalAtPoint D v f ≠ 0 := by
    by_contra! hn
    have he : LSpace D = LSpace (D - Finsupp.single v 1) := by
      refine le_antisymm ?_ (lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)))
      intro f hf
      exact (evalAtPoint_zero_iff v (⟨f, hf⟩ : LSpace D)).mp (hn ⟨f, hf⟩)
    unfold ell at h
    rw [he] at h
    exact lt_irrefl _ h
  obtain ⟨f, hf⟩ := hex
  refine ⟨(evalAtPoint D v f)⁻¹ • f, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]

end AlgebraicCurve.LSpace
