/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Residue.ConstantResidueRationality
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGeneration
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Cofinal actual constant stages splitting any finite family of places

A common multiple of the specified residue degrees and the degree of the
initial finite constant field gives a later actual finite Galois constant
stage. At every subsequent degree divisible by this one, every place above
the specified finite family is rational over the new constants.

The stage, its algebra, and the change of constants on places are the existing
ones. Applying the theorem to the support of an original boundary modulus
therefore does not assume that the boundary already splits over the base.
-/

@[expose] public section

open AlgebraicCurve
open scoped BigOperators

namespace FunctionField

variable {k K Ω : Type*} [Field k] [Finite k] [Field K] [Field Ω]
  [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  [IsCurveOver k K]

/-- In the original constant stage, changing only the coefficient field of
an existing place makes it rational whenever its original residue degree
divides the actual degree of the adjoined constants. -/
theorem constantExtension_place_isRational_of_degree_dvd
    (C : IntermediateField k Ω) [FiniteDimensional k C]
    (w : Place k (constantExtensionStage (K := K) C))
    (hdegree : (w.restrict K).deg ∣ Module.finrank k C) :
    let _ : Algebra C (constantExtensionStage (K := K) C) := constantAlgebra (K := K) C
    let _ : IsScalarTower k C (constantExtensionStage (K := K) C) :=
      constantScalarTower (K := K) C
    (w.extendConstants C).IsRational := by
  intro algC towerC
  have : IsScalarTower k K (constantExtensionStage (K := K) C) :=
    IntermediateField.isScalarTower (R := k) (IntermediateField.adjoin K (C : Set Ω))
  have : FiniteDimensional K (constantExtensionStage (K := K) C) :=
    finiteDimensional_constantExtension_of_finite (K := K) C
  have : IsGalois K (constantExtensionStage (K := K) C) :=
    isGalois_constantExtension (K := K) C
  have hgen : Algebra.adjoin K
      (Set.range (algebraMap C (constantExtensionStage (K := K) C))) = ⊤ :=
    constantExtension_adjoin_constants (K := K) C
  have hforget : (w.extendConstants C).forgetConstants (K := k) = w := Place.ext rfl
  apply Place.isRational_of_constantExtension_degree_dvd
    (k := k) (C := C) (K := K) (L := constantExtensionStage (K := K) C)
    hgen (w.extendConstants C)
  simpa only [hforget] using hdegree

variable [IsSepClosed Ω]

/-- Beyond any specified finite constant field, one actual degree splits
all places in a specified finite family. Every degree divisible by the chosen
one still contains the initial constant field and its original function-field
compositum, and all places over that family are rational over the new constants. -/
theorem exists_constantStage_splitting_places_above
    (D : IntermediateField k Ω) [FiniteDimensional k D] (S : Finset (Place k K)) :
    ∃ n : ℕ+, ∀ m : ℕ+, (n : ℕ) ∣ (m : ℕ) →
      let C := (finiteConstantsInClosure k Ω (m : ℕ)).toIntermediateField
      D ≤ C ∧
      (constantExtensionStage (K := K) D).toIntermediateField ≤
        (constantExtensionStage (K := K) C).toIntermediateField ∧
      let _ : Algebra C (constantExtensionStage (K := K) C) := constantAlgebra (K := K) C
      let _ : IsScalarTower k C (constantExtensionStage (K := K) C) :=
        constantScalarTower (K := K) C
      ∀ w : Place k (constantExtensionStage (K := K) C),
        w.restrict K ∈ S → (w.extendConstants C).IsRational := by
  classical
  let d : ℕ := ∏ v ∈ S, v.deg
  have hd : 0 < d := Finset.prod_pos (fun v _hv => by
    have : Module.Finite k v.ResidueField := IsCurveOver.finiteResidue v
    exact Module.finrank_pos)
  let n : ℕ+ := ⟨Module.finrank k D * d,
    Nat.mul_pos (Module.finrank_pos (R := k) (M := D)) hd⟩
  have hDn : Module.finrank k D ∣ (n : ℕ) := ⟨d, rfl⟩
  have hdegrees (v : Place k K) (hv : v ∈ S) : v.deg ∣ (n : ℕ) :=
    (Finset.dvd_prod_of_mem (fun v : Place k K => v.deg) hv).trans
      ⟨Module.finrank k D, Nat.mul_comm _ _⟩
  refine ⟨n, ?_⟩
  intro m hnm C
  have hDC : D ≤ C := le_finiteConstantsInClosure_of_finrank_dvd
    k Ω D (m : ℕ) (hDn.trans hnm)
  refine ⟨hDC, ?_, ?_⟩
  · exact IntermediateField.adjoin.mono K (D : Set Ω) (C : Set Ω) hDC
  · intro algC towerC w hw
    have hdegree : (w.restrict K).deg ∣ Module.finrank k C := by
      change (w.restrict K).deg ∣ Module.finrank k (finiteConstantsInClosure k Ω (m : ℕ))
      rw [finrank_finiteConstantsInClosure]
      exact (hdegrees (w.restrict K) hw).trans hnm
    exact constantExtension_place_isRational_of_degree_dvd C w hdegree

end FunctionField
