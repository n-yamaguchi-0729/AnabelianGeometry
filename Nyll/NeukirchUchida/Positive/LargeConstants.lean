/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerCoefficients
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! # Arbitrarily large finite levels of algebraic constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {Ω A : Type*} [Field Ω] [IsAlgClosed Ω] [Field A]

/-- Arbitrary finite extensions of the constants can be imposed before
choosing a finite subfield of cardinality exceeding a given threshold. -/
theorem exists_large_constant_field (k : Type*) [Field k] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] {s : Set Ω} (hs : s.Finite) (N : ℕ) :
    ∃ l : IntermediateField k Ω, Finite l ∧ N < Nat.card l ∧ s ⊆ (l : Set Ω) := by
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq Ω (N + 1)
  let S := s ∪ (t : Set Ω)
  have : Finite S := hs.union t.finite_toSet
  let l := adjoin k S
  have : FiniteDimensional k l := finiteDimensional_adjoin
    fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Finite l := Module.finite_of_finite k
  refine ⟨l, inferInstance, ?_, fun x hx ↦ subset_adjoin k S (Or.inl hx)⟩
  let f (x : t) : l := ⟨x, subset_adjoin k S (Or.inr x.property)⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun y : l ↦ (y : Ω)) h)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, ht] at h
  exact h

/-- A large finite constant field can also be required to contain a
previously chosen coefficient field in the ambient algebraic closure. -/
theorem exists_large_constants_covering (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω]
    [Algebra.IsAlgebraic (ZMod p) Ω] (i : Ω →+* A) {k : Type*} [Field k] [Finite k]
    (a : k →+* A) {s : Set Ω} (hs : s.Finite) (N : ℕ) :
    ∃ l : IntermediateField (ZMod p) Ω, Finite l ∧ N < Nat.card l ∧ s ⊆ (l : Set Ω) ∧
      ∀ x, ∃ y : l, i y = a x := by
  have h (x : k) : ∃ z, i z = a x := by
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero, map_zero]⟩
    let _ := Fintype.ofFinite k
    let n := Fintype.card k - 1
    have : NeZero n := ⟨(Nat.sub_pos_of_lt Fintype.one_lt_card).ne'⟩
    let t := rootsOfUnity.mkOfPowEq (a x) (n := n)
      (by rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one])
    obtain ⟨y, hy⟩ := (rootsFromConstants i n).surjective t
    exact ⟨y.val.val, congrArg (fun w : rootsOfUnity n A ↦ w.val.val) hy⟩
  choose f hf using h
  obtain ⟨l, hl, hn, he⟩ := exists_large_constant_field (ZMod p)
    (hs.union (Set.finite_range f)) N
  exact ⟨l, hl, hn, fun _ hx ↦ he (Or.inl hx),
    fun x ↦ ⟨⟨f x, he (Or.inr (Set.mem_range_self _))⟩, hf x⟩⟩

end Nyll.NeukirchUchida.Positive
