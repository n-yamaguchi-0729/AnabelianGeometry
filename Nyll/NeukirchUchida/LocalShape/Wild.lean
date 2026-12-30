/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Tame
public import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Ring

/-!
# The wild kernel has residue-primary order

The action on the residue ring and its cotangent line controls the action
on every graded piece of the ideal filtration. An automorphism in this
kernel of order prime to the residue characteristic is consequently the
identity by Krull's intersection theorem.
-/

public section

namespace Nyll.NeukirchUchida.LocalShape

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R] {P : Ideal R}
    {g : G}

/-- Triviality on the first two graded pieces implies triviality on all of them. -/
theorem trivial_on_graded (h₀ : ∀ x : R, g • x - x ∈ P)
    (h₁ : ∀ x ∈ P, g • x - x ∈ P ^ 2) (n : ℕ) (x : R) (hx : x ∈ P ^ n) :
    g • x - x ∈ P ^ (n + 1) := by
  induction n generalizing x with
  | zero => simpa using h₀ x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have ha' : g • a ∈ P ^ n :=
        smul_mem_pow (P.inertia_le_stabilizer (M := G) h₀) ha
      have h : g • a * (g • b - b) ∈ P ^ (n + 2) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul ha' (h₁ b hb)
      have h' : (g • a - a) * b ∈ P ^ (n + 2) := Ideal.mul_mem_mul (ih _ ha) hb
      rw [smul_mul']
      convert (P ^ (n + 2)).add_mem h h' using 1
      ring
    · intro a b ha hb
      rw [smul_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

variable [IsDedekindDomain R] [P.IsPrime]

/-- Prime-to-residue torsion in the wild kernel acts trivially. -/
theorem wild_trivial_of_pow (hP : P ≠ ⊥) {m : ℕ} (hm : (m : R) ∉ P)
    (hg : g ^ m = 1)
    (h : ∀ i n : ℕ, ∀ x ∈ P ^ n, (g ^ i) • x - x ∈ P ^ (n + 1))
    (x : R) : g • x = x := by
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain P
    Ideal.IsPrime.ne_top', Submodule.mem_iInf]
  intro n
  induction n with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | succ n ih =>
    have hsum (i : ℕ) : (g ^ i) • x - x - (g • x - x) * (i : R) ∈ P ^ (n + 1) := by
      induction i with
      | zero => simp only [pow_zero, one_smul, sub_self, Nat.cast_zero, mul_zero, zero_mem]
      | succ i hi =>
        have hd := h i n _ ih
        rw [smul_sub, ← mul_smul, ← pow_succ] at hd
        rw [Nat.cast_succ]
        convert (P ^ (n + 1)).add_mem hd hi using 1
        ring
    by_contra hne
    exact hm (Ideal.mem_prime_of_mul_mem_pow hP hne
      (by simpa [hg] using (P ^ (n + 1)).neg_mem (hsum m)))

/-- For a faithful finite action the kernel of the tame character is an
`r`-group, where `r` is the residue characteristic. -/
theorem wild_isPGroup [Finite G] [FaithfulSMul G R] (hP : P ≠ ⊥) {r : ℕ}
    [Fact r.Prime] [CharP (R ⧸ P) r] (hI : ∀ (g : G) (x : R), g • x - x ∈ P)
    (W : Subgroup G) (hW : ∀ g ∈ W, ∀ x ∈ P, g • x - x ∈ P ^ 2) : IsPGroup r W := by
  intro g
  obtain ⟨i, m, hm, he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' r (Fact.out : r.Prime).ne_one
  have hm' : (m : R) ∉ P := by
    rwa [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ r]
  have hg : (g ^ (r ^ i)) ^ m = 1 := by rw [← pow_mul, ← he, pow_orderOf_eq_one]
  refine ⟨i, Subtype.ext (eq_of_smul_eq_smul (α := R) fun x ↦ ?_)⟩
  rw [Subgroup.coe_one, one_smul]
  exact wild_trivial_of_pow hP hm' (congrArg Subtype.val hg)
    (fun j ↦ trivial_on_graded (hI _) (hW _ (W.pow_mem (g ^ (r ^ i)).property j))) x

end Nyll.NeukirchUchida.LocalShape
