/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearValue
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Semilinear compatibility of residue and divisor evaluation -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

open IsLocalRing
open scoped Pointwise

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem evalValue (v : Place K F) (hv : v.IsRational) {f : F}
    (hf : f ∈ v.toValuationSubring) : v.HasValue f (v.evalAt f) :=
  ⟨hf, (v.algebraMap_evalAt hv hf).symm⟩

theorem Place.evalAt_smul_smul_eq_baseAut_evalAt
    (σ : SemilinearAut K F) (v : AlgebraicCurve.Place K F)
    (hv : v.IsRational) (hσv : (σ • v).IsRational) (f : F) :
    (σ • v).evalAt (σ • f) = SemilinearAut.baseAut σ (v.evalAt f) := by
  by_cases h : f ∈ v.toValuationSubring
  · have image := (evalValue v hv h).semilinear_smul σ
    exact (evalValue _ hσv image.mem).unique image
  · have outside : σ • f ∉ (σ • v).toValuationSubring := by
      intro hm
      have back := (evalValue _ hσv hm).semilinear_smul σ⁻¹
      apply h
      simpa only [inv_smul_smul] using back.mem
    simp only [Place.evalAt, dite_eq_right outside, dite_eq_right h, map_zero]

namespace SemilinearAut

variable (g : SemilinearAut K F)

private theorem support_transport (D : Divisor K F) (v : Place K F) :
    g • v ∈ (g • D).support ↔ v ∈ D.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, divisor_smul_apply_smul]

theorem isRational_support_smul (D : Divisor K F)
    (hrat : ∀ w ∈ D.support, w.IsRational) :
    ∀ w ∈ (g • D).support, w.IsRational := by
  intro w hw
  obtain ⟨v, rfl⟩ : ∃ v : Place K F, g • v = w := ⟨g⁻¹ • w, smul_inv_smul g w⟩
  rw [Place.isRational_iff_deg_eq_one, deg_smul]
  exact (Place.isRational_iff_deg_eq_one v).mp (hrat v ((support_transport g D v).mp hw))

theorem evalFun_smul {f : F} (D : Divisor K F)
    (hrat : ∀ v ∈ D.support, Place.IsRational v)
    (hmem : ∀ v ∈ D.support, f ∈ v.toValuationSubring) :
    Divisor.evalFun (g • f) (g • D) = baseAut g (Divisor.evalFun f D) := by
  classical
  rw [Divisor.evalFun_def, Divisor.evalFun_def, map_prod]
  symm
  refine Finset.prod_bij (fun v _ => g • v) (fun v h => (support_transport g D v).mpr h)
    (fun _ _ _ _ e => MulAction.injective g e) ?_ ?_
  · intro w hw
    refine ⟨g⁻¹ • w, (support_transport g D _).mp ?_, smul_inv_smul g w⟩
    rwa [smul_inv_smul]
  · intro v hv
    have image := (evalValue v (hrat v hv) (hmem v hv)).semilinear_smul g
    have rat := isRational_support_smul g D hrat _ ((support_transport g D v).mpr hv)
    rw [map_zpow₀, divisor_smul_apply_smul, (evalValue _ rat image.mem).unique image]

end SemilinearAut

end AlgebraicCurve

end
