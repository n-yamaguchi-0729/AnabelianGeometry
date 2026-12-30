/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Classes

/-!
# The induced isomorphism on Kummer classes

The map is determined by matching radical actions and has a representative-wise
description in both directions. The ambient fields and the two base fields may
live in independent universes.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

section

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [IsAlgClosure K A] [IsAlgClosure L B] {n : ℕ} [NeZero n]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

/-- The coefficient isomorphism determines a unique multiplicative equivalence
carrying all matched radicals to the prescribed power classes. -/
theorem Equivariant.existsUnique_equiv (hχ : Equivariant φ H χ) :
    ∃! e : Classes n D ≃* Classes n F, ∀ (x : Dˣ) (y : Fˣ),
      Rel φ H χ (x : D) (y : F) → e (classOf n x) = classOf n y := by
  choose f hf using hχ.exists_unit
  let e : Classes n D → Classes n F :=
    Quotient.lift (fun x ↦ classOf n (f x))
      (fun x y h ↦ ((hf x).class_iff (hf y) hχ).mp (Quotient.sound h))
  have he (x : Dˣ) (y : Fˣ) (h : Rel φ H χ (x : D) (y : F)) :
      e (classOf n x) = classOf n y :=
    ((hf x).class_iff h hχ).mp rfl
  have hi : Function.Injective e := by
    intro a b hab
    obtain ⟨x, rfl⟩ := classOf_surjective n a
    obtain ⟨y, rfl⟩ := classOf_surjective n b
    exact ((hf x).class_iff (hf y) hχ).mpr hab
  have hs : Function.Surjective e := by
    intro a
    obtain ⟨y, rfl⟩ := classOf_surjective n a
    obtain ⟨x, h⟩ := hχ.exists_preimage y
    exact ⟨classOf n x, he x y h⟩
  have hm (a b) : e (a * b) = e a * e b := by
    obtain ⟨x, rfl⟩ := classOf_surjective n a
    obtain ⟨y, rfl⟩ := classOf_surjective n b
    rw [← map_mul, he x _ (hf x), he y _ (hf y), ← map_mul]
    exact he _ _ ((hf x).mul (hf y))
  refine ⟨⟨Equiv.ofBijective e ⟨hi, hs⟩, hm⟩, he, fun e' he' ↦ MulEquiv.ext fun a ↦ ?_⟩
  obtain ⟨x, rfl⟩ := classOf_surjective n a
  exact he' x _ (hf x)

/-- Kummer transport at one finite level and one exponent. -/
noncomputable def Equivariant.equiv (hχ : Equivariant φ H χ) :
    Classes n D ≃* Classes n F :=
  hχ.existsUnique_equiv.choose

/-- Compute the class map on arbitrary representatives by comparing radicals. -/
theorem Equivariant.equiv_apply_iff (hχ : Equivariant φ H χ) (x : Dˣ) (y : Fˣ) :
    hχ.equiv (classOf n x) = classOf n y ↔ Rel φ H χ (x : D) (y : F) := by
  have he := hχ.existsUnique_equiv.choose_spec.1
  refine ⟨fun h ↦ ?_, he x y⟩
  obtain ⟨z, hz⟩ := hχ.exists_unit x
  exact hz.replace_right (h.symm.trans (he x z hz))

end

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B]

/-- In particular the isomorphism of absolute Galois groups by itself gives
an isomorphism of square classes at every finite level. -/
noncomputable def squareEquiv (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K)) :
    Classes 2 (imageFixedField φ H) ≃* Classes 2 (fixedField H.toSubgroup) := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  exact (equivariant_two φ H (squareRoots B A)).equiv

end Nyll.NeukirchUchida.KummerMap
