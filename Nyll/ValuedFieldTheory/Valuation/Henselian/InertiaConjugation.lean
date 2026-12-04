/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicExtensionUniqueness
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Conjugating valuation inertia over an algebraic extension of a Henselian field -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace ValuationSubring

/-- Over a Henselian valuation ring, every algebraic coefficient
automorphism stabilizes the original extension valuation ring. -/
theorem decompositionSubgroup_eq_top_of_henselianRing
    {E L : Type*} [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L]
    (R : ValuationSubring E) [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (V : ValuationSubring L) [R.valuation.HasExtension V.valuation] :
    V.decompositionSubgroup E = ⊤ := by
  have hInt := ValuationTheory.Henselian.valuationSubring_eq_integralClosure_of_henselianRing
    R V.valuation
  rw [ValuationSubring.valuationSubring_valuation] at hInt
  have hx (z : L) : z ∈ V ↔ IsIntegral R z := by
    rw [← mem_integralClosure_iff R L, ← ValuationSubring.mem_toSubring V z,
      ← Subalgebra.mem_toSubring]
    exact SetLike.ext_iff.mp hInt z
  apply top_unique
  intro σ _
  apply MulAction.mem_stabilizer_iff.mpr
  ext z
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hx, hx]
  let φ := (σ⁻¹).restrictScalars R
  change IsIntegral R (φ z) ↔ IsIntegral R z
  exact isIntegral_algHom_iff φ.toAlgHom φ.injective

/-- Conjugation by an automorphism in the original decomposition group
gives an automorphism of its inertia subgroup. Its underlying automorphism
of the coefficient field is the literal conjugate. -/
theorem exists_inertiaAut_conjugate
    {E L : Type*} [Field E] [Field L] [Algebra E L] (V : ValuationSubring L)
    (δ : L ≃ₐ[E] L) (hδ : δ ∈ V.decompositionSubgroup E) :
    ∃ e : MulAut (V.inertiaSubgroup E), ∀ d : V.inertiaSubgroup E,
      (e d).val.val = δ * d.val.val * δ⁻¹ := by
  let : (V.inertiaSubgroup E).Normal := by
    unfold ValuationSubring.inertiaSubgroup
    infer_instance
  let δ₀ : V.decompositionSubgroup E := ⟨δ, hδ⟩
  let e : MulAut (V.inertiaSubgroup E) := MulAut.conjNormal δ₀
  refine ⟨e, fun d ↦ ?_⟩
  exact congrArg Subtype.val (MulAut.conjNormal_apply δ₀ d)

end ValuationSubring
