/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

/-! # Elimination of the ordered tail coordinates in a linear system -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

private theorem coordinate_dual_sum (f : Module.Dual K (Fin k → K)) (y : Fin k → K) :
    ∑ i, f (Pi.basisFun K (Fin k) i) * y i = f y := by
  conv_rhs => rw [← (Pi.basisFun K (Fin k)).sum_repr y, map_sum]
  simp only [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm]

/-- There are no nonzero relations among the coordinates exactly
when all coordinate vectors can be prescribed. -/
theorem independent_coordinates_iff (L : V →ₗ[K] (Fin k → K)) :
    (∀ v : Fin k → K, (∀ x, ∑ i, v i * L x i = 0) → v = 0) ↔
      Function.Surjective L := by
  constructor
  · intro h
    apply LinearMap.dualMap_injective_iff.mp
    intro f g he
    have hfg := h (fun i => (f - g) (Pi.basisFun K (Fin k) i)) (by
      intro x
      rw [coordinate_dual_sum]
      exact sub_eq_zero.mpr (DFunLike.congr_fun he x))
    apply LinearMap.ext
    intro y
    rw [← sub_eq_zero]
    change (f - g) y = 0
    rw [← coordinate_dual_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (f - g) (Pi.basisFun K (Fin k) i) = 0 from congrFun hfg i, zero_mul]
  · intro h v hv
    funext i
    obtain ⟨x, hx⟩ := h (Pi.single i 1)
    have he := hv x
    rw [hx, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Pi.single_eq_same, mul_one] at he
    · exact he
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]

/-- The inhomogeneous equation on the coordinates is soluble precisely
when the extra functional vanishes on the kernel. -/
theorem exists_coordinate_weights (L : V →ₗ[K] (Fin k → K)) (f : Module.Dual K V)
    (hf : ∀ x, L x = 0 → f x = 0) :
    ∃ v : Fin k → K, ∀ x, (∑ i, v i * L x i) + f x = 0 := by
  have hm : -f ∈ LinearMap.range L.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    rw [LinearMap.neg_apply, hf x hx, neg_zero]
  obtain ⟨g, hg⟩ := hm
  refine ⟨fun i => g (Pi.basisFun K (Fin k) i), fun x => ?_⟩
  rw [coordinate_dual_sum, show g (L x) = -f x from DFunLike.congr_fun hg x,
    neg_add_cancel]

end AlgebraicCurve.Divisor.ThetaCycle
