/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.FrobeniusPowers
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # The centralizer of an absolute Galois group in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {k K A : Type*} [Field k] [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (x : A), σ (g x) = g (σ x))

include k hσ in
private theorem compare_on_finite_level {d r : ℤ} (h : Exponents p σ d r)
    (x : A) (hx : x ≠ 0) : σ x ^ d = x ^ r := by
  have : Algebra.IsAlgebraic K A := IsAlgClosure.isAlgebraic
  let F := adjoin K {x, σ x}
  have : FiniteDimensional K F :=
    finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  let := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.EssFiniteType.comp k K F
  let a : F := ⟨x, subset_adjoin _ _ (Set.mem_insert _ _)⟩
  let b : F := ⟨σ x, subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have he := h.pow_eq (k := k) (F := F) (x := a) (y := b)
    (fun g ↦ hσ (g.restrictScalars K)) (fun e ↦ hx (congrArg Subtype.val e)) rfl
  have he' := congrArg (algebraMap F A) he
  rw [map_zpow₀, map_zpow₀] at he'
  exact he'

variable [Infinite K]

include k hσ in
/-- Over an infinite finitely generated field over a finite field, every automorphism
of the algebraic closure commuting with the absolute Galois group is an integral
power of Frobenius. A pair of natural exponents allows negative powers as well. -/
theorem centralizer_frobenius : ∃ i j : ℕ, ∀ x : A, σ x ^ p ^ i = x ^ p ^ j := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K A := IsAlgClosure.isAlgebraic
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  obtain ⟨t, ht⟩ : ∃ t : K, Transcendental k t := by
    by_contra! hc
    have : Algebra.IsAlgebraic k K := ⟨hc⟩
    have : Module.Finite k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Finite K := Module.finite_of_finite k
    exact not_finite K
  let y := σ (algebraMap K A t)
  let F := K⟮y⟯
  have : FiniteDimensional K F := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have : IsAlgClosure F A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  let := ((algebraMap K F).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.EssFiniteType.comp k K F
  have : CharP F p := charP_of_injective_ringHom (algebraMap K F).injective p
  obtain ⟨d, r, hd, h⟩ := exponents_of_order (F := F) (σ := σ) (p := p)
    (y := ⟨y, mem_adjoin_simple_self K y⟩) (fun g ↦ hσ (g.restrictScalars K))
    ((transcendental_algebraMap_iff (algebraMap K F).injective).mpr ht) rfl
  exact h.frobenius hd (compare_on_finite_level (k := k) σ hσ h)

end Nyll.NeukirchUchida.Positive
