/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantCardinality
public import Nyll.NeukirchUchida.Positive.ConstantExtension
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FullConstantProjection
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Functoriality of the arithmetic projection -/

public section

universe u

open FunctionField LocalClassFieldTheory

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include k l in
/-- Arithmetic degrees measured with respect to isomorphic finite scalar
fields coincide, even if the chosen fields are smaller than the full constants. -/
theorem absolute_constant_degree_eq {c d : Type*} [Field c] [Field d] [Finite c] [Finite d]
    [Algebra c K] [Algebra d L] [Algebra c A] [Algebra d B]
    [IsScalarTower c K A] [IsScalarTower d L B] [IsSepClosed A] [IsSepClosed B]
    (τ : c ≃+* d) (g : Gal(A/K)) :
    absoluteConstantDegree c K A g = absoluteConstantDegree d L B (φ g) := by
  let _ : Fintype c := Fintype.ofFinite c
  let _ : Fintype d := Fintype.ofFinite d
  let C := separableClosure c A
  let D := separableClosure d B
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed c
  have : IsAlgClosed D := IsAlgClosure.isAlgClosed d
  let e : C ≃+* D := IsAlgClosure.equivOfEquiv C D τ
  have he (a : c) : e (algebraMap c C a) = algebraMap d D (τ a) :=
    IsAlgClosure.equivOfEquiv_algebraMap C D τ a
  let σ := absoluteConstantRestriction c K A g
  let ρ := absoluteConstantRestriction d L B (φ g)
  have h := residueAbsoluteDegreeIn_semilinear_conjugation c C τ e he σ
  change residueAbsoluteDegreeIn c C σ = residueAbsoluteDegreeIn d D ρ
  rw [← h]
  refine congrArg (residueAbsoluteDegreeIn d D) (AlgEquiv.ext fun x ↦ ?_)
  change e (σ (e.symm x)) = ρ x
  obtain ⟨y, hy, hy'⟩ := align_constants k l c C.val.toRingHom
    (D.val.toRingHom.comp e.toRingHom) φ g (e.symm x)
  have hσ : σ (e.symm x) = y :=
    Subtype.ext (((g.restrictScalars c).restrictNormal_commutes C (e.symm x)).trans hy)
  rw [hσ]
  change φ g (e (e.symm x) : B) = (e y : B) at hy'
  rw [e.apply_symm_apply] at hy'
  exact Subtype.ext (hy'.symm.trans
    (((φ g).restrictScalars d).restrictNormal_commutes D x).symm)

/-- Every specified topological Galois isomorphism preserves the full
arithmetic projection, with both profinite degrees normalized by the entire
finite field of constants of the corresponding ground field. -/
theorem arithmetic_projection_eq (g : Gal(A/K)) :
    (fullConstantProjection k K A).degree g = (fullConstantProjection l L B).degree (φ g) := by
  let C := algebraicClosure k K
  let D := algebraicClosure l L
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k K
  have : Finite D := FieldTheory.finite_algebraicClosure_of_finite_base l L
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype D := Fintype.ofFinite D
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have hc : Fintype.card C = Fintype.card D := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact constant_card_eq k l φ
  exact absolute_constant_degree_eq k l φ (FiniteField.ringEquivOfCardEq hc) g

/-- In particular the geometric kernel is intrinsic to the topological
Galois group, independently of the two choices of finite base fields. -/
theorem geometric_kernel_iff [Algebra k A] [Algebra l B]
    [IsScalarTower k K A] [IsScalarTower l L B] (g : Gal(A/K)) :
    g ∈ (constantExtension k K A).fixingSubgroup ↔
      φ g ∈ (constantExtension l L B).fixingSubgroup := by
  unfold constantExtension
  rw [← fullConstantProjection_inertia, ← fullConstantProjection_inertia]
  change (fullConstantProjection k K A).degree g = 1 ↔
    (fullConstantProjection l L B).degree (φ g) = 1
  rw [arithmetic_projection_eq k l φ]

end Nyll.NeukirchUchida.Positive
