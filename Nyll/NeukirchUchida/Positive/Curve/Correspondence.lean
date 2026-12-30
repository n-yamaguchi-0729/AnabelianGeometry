/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Realization
public import Nyll.NeukirchUchida.Positive.Rank.Dimension
public import Nyll.NeukirchUchida.Positive.PerfectionDescent

/-! # The Isom correspondence with one curve field -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (hd : Algebra.trdeg k K = 1 ∨ Algebra.trdeg l L = 1)

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

include hd

private theorem both_curve_fields (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    Algebra.trdeg k K = 1 ∧ Algebra.trdeg l L = 1 := by
  have h := trdeg_eq_of_iso k l φ
  rcases hd with hK | hL
  · rw [hK, Cardinal.lift_one] at h
    exact ⟨hK, Cardinal.lift_inj.mp (h.symm.trans Cardinal.lift_one.symm)⟩
  · rw [hL, Cardinal.lift_one] at h
    exact ⟨Cardinal.lift_inj.mp (h.trans Cardinal.lift_one.symm), hL⟩

/-- It suffices that either one of the two fields has transcendence degree one.
The statement recovers the original base fields themselves. -/
theorem pointed_of_curve : Pointed K L A B := by
  intro φ
  exact curvePointed_of_trdeg_eq_one k l (both_curve_fields k l hd φ).2 φ

/-- A continuous isomorphism of the absolute Galois groups exists precisely
when the original fields are isomorphic. The isomorphism need not be linear
over any specified finite field. -/
theorem nonempty_iso_iff_of_curve :
    Nonempty (Gal(A/K) ≃ₜ* Gal(B/L)) ↔ Nonempty (L ≃+* K) := by
  let h : Pointed K L A B := pointed_of_curve k l hd
  exact ⟨fun ⟨φ⟩ ↦ ⟨h.base φ⟩,
    fun ⟨σ⟩ ↦ ⟨(h.algebraicOuterEquiv σ).out⟩⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The outer correspondence for perfections is bijective with no choice of
transcendence parameters and no assumption on the other field's dimension. -/
theorem outerMap_bijective_of_curve :
    Function.Bijective (outerMap (K := K) (L := L) (A := A) (B := B) p) := by
  have aux (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
      Function.Bijective (outerMap (K := K) (L := L) (A := A) (B := B) p) := by
    obtain ⟨hK, hL⟩ := both_curve_fields k l hd φ
    obtain ⟨a, h₁, h₂⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one hK
    obtain ⟨b, h₃, h₄⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one hL
    exact curve_outerMap_bijective k l p
  let f := outerMap (K := K) (L := L) (A := A) (B := B) p
  exact ⟨fun x _ h ↦ (aux (f x).out).1 h, fun y ↦ (aux y.out).2 y⟩

/-- Each isomorphism of perfections of curve fields singles out one
isomorphism of the original fields after Frobenius normalization. -/
theorem existsUnique_original_of_curve (τ : Q ≃+* P) :
    ∃! σ : L ≃+* K, ∃ i j : ℕ, ∀ x : L,
      τ (algebraMap L Q x) ^ p ^ i = algebraMap K P (σ x) ^ p ^ j := by
  have hK := (both_curve_fields k l hd (toOuter τ).out).1
  obtain ⟨a, h₁, h₂⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one hK
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite K := Infinite.of_injective _ (algebraMap (RatFunc k) K).injective
  exact existsUnique_original (k := k) p (pointed_of_curve k l hd) τ

end Nyll.NeukirchUchida.Positive
