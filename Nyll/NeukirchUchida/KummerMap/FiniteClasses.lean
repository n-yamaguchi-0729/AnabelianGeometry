/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.BaseEquiv
public import Mathlib.GroupTheory.OrderOfElement

/-! # Recovering finite multiplicative groups from their power classes -/

public section

namespace Nyll.NeukirchUchida.KummerMap

variable {F E : Type*} [Field F] [Field E]

/-- At every multiple of the group order the class projection is injective. -/
theorem classOf_injective_of_card_dvd {n : ℕ} (h : Nat.card Fˣ ∣ n) :
    Function.Injective (classOf n (F := F)) := by
  intro x y he
  obtain ⟨a, ha⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change a ^ n = x / y at ha
  obtain ⟨m, rfl⟩ := h
  rw [pow_mul, pow_card_eq_one', one_pow] at ha
  exact div_eq_one.mp ha.symm

/-- A compatible family of power-class equivalences between finite fields
comes from a unique multiplicative equivalence. A common multiple of the
two group orders suffices, with no cardinality comparison assumed. -/
theorem existsUnique_finite_lift [Finite F] [Finite E]
    (r : ∀ n : ℕ, [NeZero n] → Classes n F ≃* Classes n E)
    (h : ∀ {m n : ℕ} [NeZero m] [NeZero n] (d : m ∣ n) x, reduce d (r n x) = r m (reduce d x)) :
    ∃! f : Fˣ ≃* Eˣ, ∀ n : ℕ, [NeZero n] → r n = Classes.congr n f := by
  let N := Nat.card Fˣ * Nat.card Eˣ
  have : NeZero N := ⟨Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'⟩
  have hi : Function.Injective (classOf N (F := F)) :=
    classOf_injective_of_card_dvd (dvd_mul_right _ _)
  have hj : Function.Injective (classOf N (F := E)) :=
    classOf_injective_of_card_dvd (dvd_mul_left _ _)
  let p := MulEquiv.ofBijective (classOf N (F := F)) ⟨hi, classOf_surjective N⟩
  let q := MulEquiv.ofBijective (classOf N (F := E)) ⟨hj, classOf_surjective N⟩
  let f := p.trans ((r N).trans q.symm)
  have hf (x : Fˣ) : r N (classOf N x) = classOf N (f x) :=
    (q.apply_symm_apply (r N (p x))).symm
  refine ⟨f, ?_, ?_⟩
  · intro n _
    apply MulEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := classOf_surjective n z
    obtain ⟨y, hy⟩ := classOf_surjective (N * n) (r (N * n) (classOf (N * n) x))
    have hN := h (dvd_mul_right N n) (classOf (N * n) x)
    rw [← hy, reduce_classOf, reduce_classOf, hf] at hN
    have hn := h (dvd_mul_left n N) (classOf (N * n) x)
    rw [← hy, reduce_classOf, reduce_classOf, hj hN] at hn
    exact hn.symm
  · intro g hg
    apply MulEquiv.ext
    intro x
    apply hj
    rw [← hf, hg N, Classes.congr_classOf]

end Nyll.NeukirchUchida.KummerMap
