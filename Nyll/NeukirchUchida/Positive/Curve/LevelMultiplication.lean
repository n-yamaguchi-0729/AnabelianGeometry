/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.SeparableLevels
public import Nyll.NeukirchUchida.Positive.Curve.ValuationTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve

/-! # Canonical multiplicative maps on matched finite Galois levels -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel ClassFieldTheory.FunctionField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Places" F:max => {V : ValuationSubring F // V ≠ ⊤}

private theorem compare_prolongations {D C : Type*} [Field D] [Field C]
    [Algebra K D] [Algebra L C] [Algebra D A] [Algebra C B]
    [IsScalarTower K D A] [IsScalarTower L C B]
    [IsAlgClosure D A] [IsAlgClosure C B]
    [Algebra k D] [Algebra l C] [Algebra (RatFunc k) D] [Algebra (RatFunc l) C]
    [IsScalarTower k (RatFunc k) D] [IsScalarTower l (RatFunc l) C]
    [_root_.FunctionField k D] [_root_.FunctionField l C]
    (ψ : Gal(A/D) ≃ₜ* Gal(B/C))
    (hψ : ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K)) :
    curveEquiv k l ψ = curveEquiv k l φ := by
  apply Equiv.ext
  intro u
  apply (curveEquiv_eq_iff k l ψ u _).mpr
  intro g
  have h := (curveEquiv_eq_iff k l φ u _).mp rfl (g.restrictScalars K)
  rw [← hψ] at h
  exact h

private theorem level_equivalence {D C : Type*} [Field D] [Field C]
    [Algebra K D] [Algebra L C] [FiniteDimensional K D] [FiniteDimensional L C]
    (i : D →+* A) (j : C →+* B)
    (hi : ∀ x, algebraMap K A x = i (algebraMap K D x))
    (hj : ∀ x, algebraMap L B x = j (algebraMap L C x))
    (h : ∀ g : Gal(A/K), (∀ x, g (i x) = i x) ↔ ∀ y, φ g (j y) = j y) :
    ∃! f : D ≃* C, PreservesPlaces (curveEquiv k l φ) i j f := by
  let _ : Algebra D A := i.toAlgebra
  let _ : Algebra C B := j.toAlgebra
  have : IsScalarTower K D A := IsScalarTower.of_algebraMap_eq hi
  have : IsScalarTower L C B := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure D A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) D⟩
  have : IsAlgClosure C B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) C⟩
  obtain ⟨ψ, hψ⟩ := restrict_absolute (D := D) (C := C) φ h
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  let _ : Algebra l C := ((algebraMap L C).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower l L C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let p := finiteExtensionRatFuncAlgebra k K D
  let q := finiteExtensionRatFuncAlgebra l L C
  let _ : Algebra (RatFunc k) D := p.val
  let _ : Algebra (RatFunc l) C := q.val
  have : IsScalarTower k (RatFunc k) D := p.property.1
  have : IsScalarTower l (RatFunc l) C := q.property.1
  have : _root_.FunctionField k D := p.property.2
  have : _root_.FunctionField l C := q.property.2
  rw [← compare_prolongations k l φ ψ hψ]
  exact ⟨curveMultiplication k l ψ, curveMultiplication_preserves k l ψ,
    fun _ h ↦ eq_curveMultiplication k l ψ h⟩

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B
local notation "Matched" => Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ)

variable {D : FiniteGaloisIntermediateField K (separableClosure K A)}
    {C : FiniteGaloisIntermediateField L (separableClosure L B)}

/-- On matched levels the original prolongation test determines a
unique multiplicative equivalence. There is no choice of parameters
or constants in its characterization. -/
theorem existsUnique_levelMultiplication (m : Matched D C) :
    ∃! f : D ≃* C, PreservesPlaces (curveEquiv k l φ) (sepLevelMap D) (sepLevelMap C) f := by
  exact level_equivalence k l φ (sepLevelMap D) (sepLevelMap C)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fixes_level m)

/-- The unique multiplicative map of a matched pair. -/
def levelMultiplication (m : Matched D C) : D ≃* C :=
  (existsUnique_levelMultiplication k l φ m).choose

/-- The chosen map transports valuation rings and principal units
on the original prolongations. -/
theorem levelMultiplication_preserves (m : Matched D C) :
    PreservesPlaces (curveEquiv k l φ) (sepLevelMap D) (sepLevelMap C)
      (levelMultiplication k l φ m) :=
  (existsUnique_levelMultiplication k l φ m).choose_spec.1

end Nyll.NeukirchUchida.Positive
