/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gluing
public import Nyll.NeukirchUchida.KummerAction
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.Finite.Basic

/-! # Nontrivial cyclotomic action on every open subgroup -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {k K S : Type*} [Field k] [Finite k] [Field K] [Field S] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra K S] [IsSepClosure K S]

private theorem not_primitive_large {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : Nat.card F < n) (x : F) : ¬ IsPrimitiveRoot x n := by
  intro hx
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hn
  have hx' := hx.ne_zero (Nat.zero_lt_of_lt hn).ne'
  have hd := (hx.pow_eq_one_iff_dvd _).mp (FiniteField.pow_card_sub_one_eq_one x hx')
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))) hd
  omega

include k in
/-- Every open subgroup moves some root of unity of prime power order
for any fixed prime different from the characteristic. -/
theorem moves_primary_root (H : OpenSubgroup Gal(S/K)) {ℓ : ℕ} (hp : ℓ.Prime)
    [NeZero (ℓ : S)] : ∃ (g : Gal(S/K)) (r : ℕ) (z : S),
      g ∈ H ∧ z ^ ℓ ^ r = 1 ∧ g z ≠ z := by
  let D := fixedField H.toSubgroup
  have : FiniteDimensional K D := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  let := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.EssFiniteType.comp k K D
  let C := algebraicClosure k D
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k D
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (Nat.card C) hp.one_lt
  have : NeZero ((ℓ ^ r : ℕ) : S) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  have : IsSepClosed S := IsSepClosure.sep_closed K
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot S (ℓ ^ r)
  by_contra! h
  let y : D := ⟨z, (mem_fixedField_iff _ _).mpr (fun g hg ↦ h g r z hg hz.pow_eq_one)⟩
  have hy : IsPrimitiveRoot y (ℓ ^ r) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap D S) hz (algebraMap D S).injective
  have hy' : y ∈ C := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (pow_pos hp.pos r) (by rw [hy.pow_eq_one]; exact isAlgebraic_one))
  let w : C := ⟨y, hy'⟩
  exact not_primitive_large hr w
    (IsPrimitiveRoot.of_map_of_injective (f := algebraMap C D) hy (algebraMap C D).injective)

end Nyll.NeukirchUchida.Positive
