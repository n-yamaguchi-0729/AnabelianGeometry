/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantCardinality
public import Nyll.NeukirchUchida.Positive.Rank.StableLimit
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The constant fields at corresponding Galois levels -/

public section

universe u

open Nyll.NeukirchUchida.GaloisLevel

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- Scalar extension along a compatible pair of embeddings preserves the
cardinality of the full fields of constants. -/
private theorem constant_equiv_of_match {E F : Type*} [Field E] [Field F]
    [Algebra K E] [Algebra L F] [FiniteDimensional K E] [FiniteDimensional L F]
    [Algebra k E] [Algebra l F] [IsScalarTower k K E] [IsScalarTower l L F]
    (i : E →+* A) (j : F →+* B)
    (hi : ∀ x, algebraMap K A x = i (algebraMap K E x))
    (hj : ∀ x, algebraMap L B x = j (algebraMap L F x))
    (h : ∀ g : Gal(A/K), (∀ x, g (i x) = i x) ↔ ∀ y, φ g (j y) = j y) :
    Nonempty (algebraicClosure l F ≃+* algebraicClosure k E) := by
  let _ : Algebra E A := i.toAlgebra
  let _ : Algebra F B := j.toAlgebra
  have : IsScalarTower K E A := IsScalarTower.of_algebraMap_eq hi
  have : IsScalarTower L F B := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure E A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  have : IsAlgClosure F B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) F⟩
  obtain ⟨ψ, -⟩ := restrict_absolute (D := E) (C := F) φ h
  have : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  have : Infinite F := Infinite.of_injective _ (algebraMap L F).injective
  have : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k K E
  have : Algebra.EssFiniteType l F := Algebra.EssFiniteType.comp l L F
  have : Finite (algebraicClosure k E) := FieldTheory.finite_algebraicClosure_of_finite_base k E
  have : Finite (algebraicClosure l F) := FieldTheory.finite_algebraicClosure_of_finite_base l F
  let _ := Fintype.ofFinite (algebraicClosure k E)
  let _ := Fintype.ofFinite (algebraicClosure l F)
  refine ⟨FiniteField.ringEquivOfCardEq ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (constant_card_eq k l ψ).symm

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B

local notation "Matched" => Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ)

variable {D : FiniteGaloisIntermediateField K (separableClosure K A)}
    {C : FiniteGaloisIntermediateField L (separableClosure L B)}

include k l in
/-- The prescribed isomorphism on a matched pair of finite Galois groups
has identical actions on any common field of algebraic constants. -/
theorem matched_constant_action (m : Matched D C) {Ω : Type*} [Field Ω]
    (c : Type*) [Field c] [Finite c]
    [Algebra c Ω] [Algebra.IsAlgebraic c Ω] (i : Ω →+* D) (j : Ω →+* C)
    (σ : Gal(D/K)) (x : Ω) :
    ∃ y : Ω, σ (i x) = i y ∧ m.equiv σ (j x) = j y := by
  let r (g : Gal(A/K)) :=
    AlgEquiv.restrictNormalHom D.toIntermediateField (separableGalois K A g)
  have hr : Function.Surjective r :=
    (AlgEquiv.restrictNormalHom_surjective S).comp (separableGalois K A).surjective
  obtain ⟨g, rfl⟩ := hr σ
  obtain ⟨y, hy, hy'⟩ := align_constants k l c ((sepLevelMap D).comp i)
    ((sepLevelMap C).comp j) φ g x
  refine ⟨y, (sepLevelMap D).injective ((sepLevelMap_action D g _).trans hy),
    (sepLevelMap C).injective ?_⟩
  unfold r
  rw [m.equiv_restrict, onSeparables_apply]
  exact (sepLevelMap_action C (φ g) _).trans hy'

/-- The full finite fields of constants at matched finite levels have an
isomorphism. Every such isomorphism is equivariant for the finite quotient. -/
theorem matched_constant_equiv (m : Matched D C) [Algebra k D] [Algebra l C]
    [IsScalarTower k K D] [IsScalarTower l L C] :
    Nonempty (algebraicClosure l C ≃+* algebraicClosure k D) ∧
      ∀ (e : algebraicClosure l C ≃+* algebraicClosure k D) (σ : Gal(D/K))
        (x : algebraicClosure l C),
        e (((m.equiv σ).restrictScalars l).algebraicClosure x) =
          (σ.restrictScalars k).algebraicClosure (e x) := by
  constructor
  · exact constant_equiv_of_match k l φ (sepLevelMap D) (sepLevelMap C)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fixes_level m)
  intro e σ x
  let i := (algebraMap (algebraicClosure k D) D).comp e.toRingHom
  let j := algebraMap (algebraicClosure l C) C
  obtain ⟨y, hy, hy'⟩ := matched_constant_action k l φ m l i j σ x
  have he : ((m.equiv σ).restrictScalars l).algebraicClosure x = y := Subtype.ext hy'
  rw [he]
  exact Subtype.ext hy.symm

end Nyll.NeukirchUchida.Positive
