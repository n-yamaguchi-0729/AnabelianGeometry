/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Lifting a system of congruences detected by integral linear forms

For a finitely generated abelian group, congruence classes admit a common
representative if every relevant direction can be detected by a linear
functional on which the classes agree with a fixed integer.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Module

universe u

variable {M : Type u} [AddCommGroup M] (r : ℕ → M → Prop)
    (he : ∀ n : ℕ, n ≠ 0 → ∃ a, r n a)
    (hc : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m ∣ n → ∀ a, r n a → r m a)
    (ha : ∀ n : ℕ, n ≠ 0 → ∀ a b, r n a → r n (a + (n : ℤ) • b))

include he hc ha in
private theorem slice {f : M →ₗ[ℤ] ℤ} {b : M} (hb : f b ≠ 0) {w : ℤ}
    (hf : ∀ n : ℕ, n ≠ 0 → ∀ a, r n a → (n : ℤ) ∣ w - f a) (n : ℕ) (hn : n ≠ 0) :
    ∃ a, r n a ∧ f a = w := by
  let m := (f b).natAbs
  have hnm := mul_ne_zero hn (show m ≠ 0 from Int.natAbs_ne_zero.mpr hb)
  obtain ⟨a, hra⟩ := he _ hnm
  have hd : (n : ℤ) * f b ∣ w - f a := by
    apply dvd_trans _ (hf _ hnm a hra)
    rw [Nat.cast_mul]
    exact mul_dvd_mul_left _ (Int.dvd_natAbs.mpr dvd_rfl)
  obtain ⟨z, hz⟩ := hd
  refine ⟨_, ha n hn a (z • b) (hc _ _ hn hnm (dvd_mul_right n m) a hra), ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm z, ← mul_assoc,
    ← hz, add_sub_cancel]

variable [Module.Finite ℤ M]
    (ht : ∀ b : M, (∀ n : ℕ, n ≠ 0 → ∀ a, r n a → r n (a + b)) ∨
      ∃ (f : M →ₗ[ℤ] ℤ) (w : ℤ), f b ≠ 0 ∧
        ∀ n : ℕ, n ≠ 0 → ∀ a, r n a → (n : ℤ) ∣ w - f a)

include he hc ha ht in
/-- Integral tests detecting each non-invariant direction give a simultaneous
representative of the entire coherent system. -/
theorem exists_rep_of_integer_tests : ∃ a, ∀ n : ℕ, n ≠ 0 → r n a := by
  induction mh : finrank ℤ M using Nat.strong_induction_on generalizing M with
  | ind m ih =>
    by_cases hs : ∀ b : M, ∀ n : ℕ, n ≠ 0 → ∀ a, r n a → r n (a + b)
    · refine ⟨0, fun n hn ↦ ?_⟩
      obtain ⟨a, hra⟩ := he n hn
      simpa using hs (-a) n hn a hra
    obtain ⟨b, hb⟩ := not_forall.mp hs
    obtain ⟨f, w, hfb, hf⟩ := (ht b).resolve_left hb
    have hs := slice r he hc ha hfb hf
    obtain ⟨a, _, hw⟩ := hs 1 one_ne_zero
    let t (n : ℕ) (x : f.ker) := r n (a + x.val)
    have hlt : finrank ℤ f.ker < m := by
      have hpos : 0 < finrank ℤ (LinearMap.range f) :=
        finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨f b, b, rfl⟩, fun h ↦ hfb (congrArg Subtype.val h)⟩
      rw [← mh, ← f.finrank_range_add_finrank_ker]
      exact Nat.lt_add_of_pos_left hpos
    suffices ∃ x, ∀ n, n ≠ 0 → t n x by
      obtain ⟨x, hx⟩ := this
      exact ⟨_, hx⟩
    apply ih _ hlt t _ _ _ _ rfl
    · intro n hn
      obtain ⟨y, hy, hy'⟩ := hs n hn
      refine ⟨⟨y - a, LinearMap.mem_ker.mpr (by rw [map_sub, hy', hw, sub_self])⟩, ?_⟩
      change r n (a + (y - a))
      rwa [add_sub_cancel]
    · exact fun p q hp hq d x ↦ hc _ _ hp hq d _
    · intro n hn x y hx
      change r n (a + (x.val + (n : ℤ) • y.val))
      rw [← add_assoc]
      exact ha n hn _ _ hx
    · intro y
      rcases ht y.val with hy | ⟨g, v, hg, hv⟩
      · left
        intro n hn x hx
        change r n (a + (x.val + y.val))
        rw [← add_assoc]
        exact hy n hn _ hx
      right
      refine ⟨g.comp f.ker.subtype, v - g a, hg, fun n hn x hx ↦ ?_⟩
      have hax := hv n hn _ hx
      rw [map_add, ← sub_sub] at hax
      exact hax

end Nyll.NeukirchUchida.Horizontal
