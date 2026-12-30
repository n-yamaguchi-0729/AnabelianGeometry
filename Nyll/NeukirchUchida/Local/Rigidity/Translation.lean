/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Orthogonal

/-! # The power basis controls the full translation operator -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

open Polynomial IntermediateField

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

omit [IsUltrametricDist A] in
private theorem sum_powers (hi : IsIntegral E z) (hd : (minpoly E z).natDegree = q)
    {w : A} (hw : w ∈ E⟮z⟯) :
    ∃ c : ℕ → E, w = ∑ i ∈ Finset.range q, algebraMap E A (c i) * z ^ i := by
  obtain ⟨P, hp, he⟩ := (adjoin.powerBasis hi).exists_eq_aeval ⟨w, hw⟩
  rw [adjoin.powerBasis_dim, hd] at hp
  have he' : w = aeval z P := by
    have h := congrArg (E⟮z⟯).val he
    rw [← aeval_algHom_apply, adjoin.powerBasis_gen] at h
    exact h
  refine ⟨P.coeff, ?_⟩
  rw [he', aeval_eq_sum_range' hp]
  simp only [Algebra.smul_def]

/-- A uniform estimate on the basis powers suffices on the whole extension,
without any factor depending on the degree or the different. -/
theorem PowerGap.extend (h : PowerGap E z q) (hi : IsIntegral E z)
    (hd : (minpoly E z).natDegree = q) (g k : Gal(A/E)) (a : A)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ n : ℕ, ‖k (z ^ n) - z ^ n - a * (g (z ^ n) - z ^ n)‖ ≤ b * ‖z ^ n‖)
    {w : A} (hw : w ∈ E⟮z⟯) : ‖k w - w - a * (g w - w)‖ ≤ b * ‖w‖ := by
  obtain ⟨c, hc⟩ := sum_powers hi hd hw
  let t := fun i ↦ algebraMap E A (c i) * z ^ i
  have he : k w - w - a * (g w - w) =
      ∑ i ∈ Finset.range q, (k (t i) - t i - a * (g (t i) - t i)) := by
    rw [hc, map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [he]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hb (norm_nonneg _))
  intro i hi
  have ht : ‖t i‖ ≤ ‖w‖ := hc.symm ▸ h.term_le c i (Finset.mem_range.mp hi)
  have he' : k (t i) - t i - a * (g (t i) - t i) =
      algebraMap E A (c i) * (k (z ^ i) - z ^ i - a * (g (z ^ i) - z ^ i)) := by
    dsimp only [t]
    rw [map_mul, map_mul, k.commutes, g.commutes]
    ring
  rw [he', norm_mul]
  refine (mul_le_mul_of_nonneg_left (hp i) (norm_nonneg _)).trans ?_
  rw [mul_left_comm, ← norm_mul]
  exact mul_le_mul_of_nonneg_left ht hb

end Nyll.NeukirchUchida.Local.Rigidity
