/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.PrimePowers
public import Nyll.NeukirchUchida.Local.Rigidity.Vanishing

/-! # A separable translation test in both characteristics -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local.Rigidity

open Polynomial

variable {E : Type*} [Field E] {p : ℕ}

/-- The three nonconstant powers are chosen to be additive modulo the
residue prime. The constant coefficient will be a uniformizer. -/
def testPoly (p : ℕ) (b c π : E) : E[X] :=
  X ^ (p ^ 2) - (C b * X ^ p - C c * X + C π)

/-- The degree is exactly the square of the residue prime, even at two. -/
theorem testPoly_monic (hp : p.Prime) (b c π : E) :
    (testPoly p b c π).Monic ∧ (testPoly p b c π).natDegree = p ^ 2 := by
  have hp' : p < p ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
  have ht : (C b * X ^ p - C c * X + C π).natDegree ≤ p := by
    refine natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ _) ?_)) ?_
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; exact hp.pos)
    rw [natDegree_C]; exact Nat.zero_le _
  unfold testPoly
  refine ⟨monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (ht.trans_lt hp'))), ?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact ht.trans_lt hp'),
    natDegree_X_pow]

private theorem testPoly_separable {b c π : E} (h : (p : E) = 0) (hc : c ≠ 0) :
    (testPoly p b c π).Separable := by
  have he : derivative (testPoly p b c π) = C c := by
    rw [testPoly, derivative_sub, derivative_add, derivative_sub, derivative_X_pow,
      derivative_C_mul, derivative_C_mul, derivative_X_pow, derivative_X, derivative_C,
      Nat.cast_pow, h, zero_pow (by decide : 2 ≠ 0), map_zero, zero_mul, zero_mul,
      mul_zero, mul_one, zero_sub, add_zero, zero_sub, neg_neg]
  rw [separable_def, he]
  exact ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩

variable {A : Type*} [NontriviallyNormedField A] [Algebra E A]

/-- Evaluate the test polynomial in the ambient field. -/
theorem testPoly_eval (p : ℕ) (b c π : E) (z : A) :
    aeval z (testPoly p b c π) =
      linearized p (algebraMap E A b) (algebraMap E A c) z - algebraMap E A π := by
  simp only [testPoly, map_sub, map_pow, aeval_X, map_add, map_mul, aeval_C, linearized]
  ring

/-- In mixed characteristic the ambient field is algebraically closed.
In equal characteristic the linear coefficient ensures separability. -/
theorem testPoly_root [IsSepClosed A] (hp : p.Prime) (hp' : ‖(p : A)‖ < 1)
    (b c π : E) (hc : (p : E) = 0 → c ≠ 0) :
    ∃ z : A, aeval z (testPoly p b c π) = 0 := by
  let P := testPoly p b c π
  let Q := P.map (algebraMap E A)
  obtain ⟨hm, hd⟩ := testPoly_monic hp b c π
  have hq : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree (hm.map _).ne_zero, hm.natDegree_map, hd]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hex : ∃ z : A, Q.IsRoot z := by
    by_cases h : (p : A) = 0
    · have h' : (p : E) = 0 := (algebraMap E A).injective
        (by rw [map_natCast, h, map_zero])
      exact IsSepClosed.exists_root Q hq (testPoly_separable h' (hc h')).map
    have := charZero_of_small_cast hp' h
    have := IsSepClosed.isAlgClosed_of_perfectField A
    exact IsAlgClosed.exists_root Q hq
  obtain ⟨z, hz⟩ := hex
  exact ⟨z, (eval_map_algebraMap P z).symm.trans hz⟩

end Nyll.NeukirchUchida.Local.Rigidity
