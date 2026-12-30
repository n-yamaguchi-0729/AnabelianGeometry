/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ForwardSums

/-! # Normalizing Frobenius translates using one aperiodic element -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {A : Type*} [Field A] {p : ℕ} [Fact p.Prime] [CharP A p]
    {a b c x y z : A}

/-- Normalize a triple of exponents by removing their common minimum.
For each of the three possible minimal coordinates the other two are
restricted by a forward orbit sum. -/
private theorem finite_normalized (ha : Aperiodic p a) (hb : Aperiodic p b)
    (hc : Aperiodic p c) :
    {r : A × A | ∃ i j l : ℕ, (i = 0 ∨ j = 0 ∨ l = 0) ∧
      r = (a ^ p ^ i, b ^ p ^ j) ∧ r.1 + r.2 = c ^ p ^ l}.Finite := by
  have h₁ := (ha.finite_sums b c).image (fun v ↦ (a, v))
  have h₂ := (hb.finite_sums a c).image (fun u ↦ (u, b))
  have h₃ := (hc.neg.finite_sums a (-b)).image (fun u ↦ (u, c - u))
  apply (h₁.union (h₂.union h₃)).subset
  rintro _ ⟨i, j, l, h, rfl, he⟩
  change a ^ p ^ i + b ^ p ^ j = c ^ p ^ l at he
  rcases h with rfl | rfl | rfl
  · rw [pow_zero, pow_one] at he ⊢
    exact Or.inl ⟨_, ⟨j, l, rfl, he⟩, rfl⟩
  · rw [pow_zero, pow_one] at he ⊢
    exact Or.inr (Or.inl ⟨_, ⟨i, l, rfl, (add_comm _ _).trans he⟩, rfl⟩)
  rw [pow_zero, pow_one] at he
  refine Or.inr (Or.inr ⟨_, ⟨i, j, rfl, ?_⟩, Prod.ext rfl ?_⟩)
  · rw [← iterateFrobenius_def p j, map_neg, iterateFrobenius_def, ← he,
      neg_add_rev, add_assoc, neg_add_cancel, add_zero]
  exact (eq_sub_of_add_eq ((add_comm _ _).trans he)).symm

private theorem simultaneous_subsingleton (ha : Aperiodic p a) (r : A × A) :
    {v : A | ∃ n m : ℕ, a ^ p ^ n = r.1 ^ p ^ m ∧ v ^ p ^ n = r.2 ^ p ^ m}.Subsingleton := by
  rintro u ⟨i, j, h, hu⟩ v ⟨l, m, h', hv⟩
  have he : a ^ p ^ (i + m) = a ^ p ^ (l + j) := by
    rw [pow_add, pow_add, pow_mul, pow_mul, h, h', pow_right_comm]
  apply iterateFrobenius_inj A p (i + m)
  have hw : v ^ p ^ (i + m) = (r.2 ^ p ^ m) ^ p ^ j := by
    rw [ha he, pow_add, pow_mul, hv]
  rw [iterateFrobenius_def, iterateFrobenius_def, hw, pow_add p i m, pow_mul, hu,
    pow_right_comm]

/-- If the images of a coordinate and its translate are each specified
up to Frobenius and the translation is fixed, there are only finitely
many possibilities for that coordinate. -/
theorem Aperiodic.finite_translates (ha : Aperiodic p a) (hb : Aperiodic p b)
    (hc : Aperiodic p c) :
    {v : A | Related p v b ∧ Related p (a + v) c}.Finite := by
  apply ((finite_normalized ha hb hc).biUnion (fun r _ ↦
    (simultaneous_subsingleton ha r).finite)).subset
  rintro v ⟨⟨i, j, hv⟩, ⟨l, n, hw⟩⟩
  let I := i + l
  let J := j + l
  let N := n + i
  let m := min I (min J N)
  have hv' : v ^ p ^ I = b ^ p ^ J := by
    unfold I J
    rw [pow_add, pow_add, pow_mul, pow_mul, hv]
  have hw' : a ^ p ^ I + b ^ p ^ J = c ^ p ^ N := by
    rw [← hv', ← iterateFrobenius_def, ← iterateFrobenius_def, ← map_add, iterateFrobenius_def]
    unfold I N
    rw [add_comm i l, pow_add, pow_add, pow_mul, pow_mul, hw]
  have hI : (a ^ p ^ (I - m)) ^ p ^ m = a ^ p ^ I := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (show m ≤ I by unfold m; omega)]
  have hJ : (b ^ p ^ (J - m)) ^ p ^ m = b ^ p ^ J := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (show m ≤ J by unfold m; omega)]
  refine Set.mem_iUnion₂.mpr ⟨_, ⟨I - m, J - m, N - m, ?_, rfl, ?_⟩, I, m, hI.symm,
    hv'.trans hJ.symm⟩
  · unfold m
    omega
  apply iterateFrobenius_inj A p m
  rw [map_add, iterateFrobenius_def, iterateFrobenius_def, iterateFrobenius_def]
  change (a ^ p ^ (I - m)) ^ p ^ m + (b ^ p ^ (J - m)) ^ p ^ m =
    (c ^ p ^ (N - m)) ^ p ^ m
  rw [hI, hJ, hw', ← pow_mul, ← pow_add, Nat.sub_add_cancel (show m ≤ N by unfold m; omega)]

end Nyll.NeukirchUchida.Positive
