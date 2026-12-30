/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Aperiodic
public import Mathlib.Algebra.Algebra.ZMod

/-! # Additive constraints on forward Frobenius orbits -/

public section

namespace Nyll.NeukirchUchida.Positive

open WithZero IntermediateField

variable {A : Type*} [Field A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    {a b c : A}

private theorem depth_bound (ha : Aperiodic p a) (b c : A) :
    ∃ N : ℕ, ∀ i j : ℕ, a + b ^ p ^ i = c ^ p ^ j → min i j ≤ N := by
  let := ZMod.algebra A p
  let s : Set A := {a, b, c}
  let F := adjoin (ZMod p) s
  have : Algebra.EssFiniteType (ZMod p) F :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.toFinite s))
  let x : F := ⟨a, subset_adjoin _ s (Or.inl rfl)⟩
  let y : F := ⟨b, subset_adjoin _ s (Or.inr (Or.inl rfl))⟩
  let z : F := ⟨c, subset_adjoin _ s (Or.inr (Or.inr rfl))⟩
  have hx : Aperiodic p x :=
    fun _ _ h ↦ ha (congrArg (fun u : F ↦ (u : A)) h)
  obtain ⟨v, hv⟩ := exists_order (hx.transcendental (ZMod p))
  refine ⟨(log (v x)).natAbs, fun i j he ↦ ?_⟩
  let m := min i j
  let t := z ^ p ^ (j - m) - y ^ p ^ (i - m)
  have ht : x = t ^ p ^ m := by
    change x = iterateFrobenius F p m t
    unfold t
    rw [map_sub, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, Nat.sub_add_cancel (min_le_right i j),
      Nat.sub_add_cancel (min_le_left i j)]
    exact Subtype.ext (eq_sub_of_add_eq he)
  have hd : p ^ m ∣ (log (v x)).natAbs := by
    rw [ht, map_pow, log_pow, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _
  exact (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hd)

/-- With the aperiodic summand fixed, the other two summands chosen from
two specified forward orbits can take only finitely many values. -/
theorem Aperiodic.finite_sums (ha : Aperiodic p a) (b c : A) :
    {v : A | ∃ i j : ℕ, v = b ^ p ^ i ∧ a + v = c ^ p ^ j}.Finite := by
  obtain ⟨N, hN⟩ := depth_bound ha b c
  have h := Set.finite_Iic N
  apply ((h.image fun i ↦ b ^ p ^ i).union (h.image fun j ↦ c ^ p ^ j - a)).subset
  rintro _ ⟨i, j, rfl, he⟩
  rcases min_le_iff.mp (hN i j he) with hi | hj
  · exact Or.inl ⟨i, hi, rfl⟩
  exact Or.inr ⟨j, hj, (eq_sub_of_add_eq (add_comm _ _ |>.trans he)).symm⟩

end Nyll.NeukirchUchida.Positive
