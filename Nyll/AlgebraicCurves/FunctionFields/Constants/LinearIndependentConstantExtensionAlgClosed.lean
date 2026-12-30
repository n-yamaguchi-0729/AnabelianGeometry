/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.BasisExtension
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Tower

/-! # Independence of the constants and the original function field

An embedding of a one-variable field takes algebraic relations over its
coordinate ring to relations over any subalgebra containing the coordinate.
Using this first for the relative algebraic closure detects transcendence.
Using it again inside the tensor product reduces injectivity to one variable.
-/

public section

open Polynomial IntermediateField

namespace AlgebraicCurve

variable {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
  [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
  [IsScalarTower K K' F'] [IsScalarTower K F F']

private theorem algebraicOverCoordinate {x : F} (finite : FiniteDimensional K⟮x⟯ F)
    {T : Type*} [CommRing T] [Nontrivial T] [Algebra K T] [Algebra K' T]
    [IsScalarTower K K' T] (j : F →ₐ[K] T) (A : Subalgebra K' T)
    (hx : j x ∈ A) (y : F) : IsAlgebraic A (j y) := by
  let B := Algebra.adjoin K ({x} : Set F)
  have : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic B F :=
    (IntermediateField.isAlgebraic_adjoin_iff_top (F := K) (s := ({x} : Set F))).mp
      inferInstance
  exact algebraic_over_generators (s := ({x} : Set F)) j A
    (fun _ h ↦ (Set.mem_singleton_iff.mp h).symm ▸ hx) y

theorem transcendental_algebraMap_of_adjoin_range_eq_top {x : F}
    (hfd : FiniteDimensional K⟮x⟯ F)
    (htr : ∃ y : F', Transcendental K' y)
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    Transcendental K' (algebraMap F F' x) := by
  intro alg
  let C := algebraicClosure K' F'
  have all : IntermediateField.adjoin K' (Set.range (algebraMap F F')) ≤ C := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨y, rfl⟩
    have rel : IsAlgebraic C (algebraMap F F' y) :=
      algebraicOverCoordinate hfd (IsScalarTower.toAlgHom K F F') C.toSubalgebra
        (mem_algebraicClosure_iff.mpr alg) y
    exact mem_algebraicClosure_iff.mpr (isIntegral_trans (R := K') _ rel.isIntegral).isAlgebraic
  rw [hgen] at all
  obtain ⟨z, hz⟩ := htr
  have mem : z ∈ C := all IntermediateField.mem_top
  exact hz (mem_algebraicClosure_iff.mp mem)

private theorem independent_coordinate
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (htr : ∃ y : F', Transcendental K' y)
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    ∃ z : Unit → F, IsTranscendenceBasis K z ∧
      AlgebraicIndependent K' (IsScalarTower.toAlgHom K F F' ∘ z) := by
  obtain ⟨x, hx, finite⟩ := hfg
  have hi : AlgebraicIndependent K (fun _ : Unit ↦ x) := algebraicIndependent_unique_type_iff.mpr hx
  refine ⟨fun _ ↦ x, hi.isTranscendenceBasis_iff_isAlgebraic.mpr ?_,
    algebraicIndependent_unique_type_iff.mpr
      (transcendental_algebraMap_of_adjoin_range_eq_top finite htr hgen)⟩
  rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  exact Algebra.IsAlgebraic.of_finite _ _

theorem constantExtensionMulMap_injective [IsAlgClosed K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (htr : ∃ y : F', Transcendental K' y)
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId K' F')
      (IsScalarTower.toAlgHom K F F') (fun _ _ => Commute.all _ _)) := by
  obtain ⟨_, hx, hi⟩ := independent_coordinate hfg htr hgen
  exact basisExtensionMulMap_injective (IsScalarTower.toAlgHom K F F') hx hi

theorem linearIndependent_of_constantFieldExtension_of_isAlgClosed (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hfg' : ∃ x : F', Transcendental K' x ∧ FiniteDimensional K'⟮x⟯ F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    {ι : Type*} {b : ι → F} (hb : LinearIndependent K b) :
    LinearIndependent K' (fun i => algebraMap F F' (b i)) := by
  obtain ⟨_, hx, hi⟩ := independent_coordinate hfg (hfg'.imp fun _ h ↦ h.1) hgen
  exact linearIndependent_of_basisExtension (IsScalarTower.toAlgHom K F F') hx hi hb

end AlgebraicCurve
