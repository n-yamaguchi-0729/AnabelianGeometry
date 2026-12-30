/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite tests for polynomial identities

An infinite subset of a field suffices to test polynomial identities. In finitely
many variables, finite dimensionality extracts a finite set of points that
works for every polynomial up to a given degree.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

variable {ι : Type} {R L : Type*} [Field L] (φ : R → L)

/-- Evaluation of bounded-degree polynomials at a family of integral points. -/
def gridRestrictions {α : Type*} (D : ℕ) (v : α → ι → R) :
    MvPolynomial.restrictTotalDegree ι L D →ₗ[L] (α → L) :=
  LinearMap.pi fun i ↦
    (MvPolynomial.aeval (φ ∘ v i)).toLinearMap.comp
      (MvPolynomial.restrictTotalDegree ι L D).subtype

/-- Coordinate formula for evaluation at integral points. -/
theorem gridRestrictions_apply {α : Type*} (D : ℕ) (v : α → ι → R)
    (g : MvPolynomial.restrictTotalDegree ι L D) (i : α) :
    gridRestrictions φ D v g i = MvPolynomial.eval (φ ∘ v i) g.val := by
  rw [← MvPolynomial.aeval_eq_eval]
  rfl

/-- Polynomials are determined by their values on a product of infinite subsets. -/
theorem eq_zero_of_eval_integral [Infinite R] (hφ : Function.Injective φ) {g : MvPolynomial ι L}
    (h : ∀ n : ι → R, MvPolynomial.eval (φ ∘ n) g = 0) : g = 0 := by
  apply MvPolynomial.funext_set (fun _ ↦ Set.range φ)
    (fun _ ↦ Set.infinite_range_of_injective hφ)
  intro x hx
  choose n hn using fun i ↦ hx i (Set.mem_univ i)
  rw [map_zero]
  have he : x = φ ∘ n := funext fun i ↦ (hn i).symm
  rw [he]
  exact h n

private def vanishing (D : ℕ) (s : Finset (ι → R)) :
    Submodule L (MvPolynomial.restrictTotalDegree ι L D) :=
  LinearMap.ker (gridRestrictions φ D (fun i : s ↦ i.val))

private theorem mem_vanishing {D : ℕ} {s : Finset (ι → R)}
    {g : MvPolynomial.restrictTotalDegree ι L D} :
    g ∈ vanishing φ D s ↔
      ∀ n ∈ s, MvPolynomial.eval (φ ∘ n) g.val = 0 := by
  rw [vanishing, LinearMap.mem_ker]
  constructor
  · intro h n hn
    rw [← gridRestrictions_apply φ D (fun i : s ↦ i.val) g ⟨n, hn⟩, h]
    rfl
  intro h
  funext i
  exact (gridRestrictions_apply φ D (fun i : s ↦ i.val) g i).trans (h i.val i.prop)

/-- Finitely many integral points detect polynomial identities up to any
prescribed total degree. -/
theorem exists_detecting_grid [Infinite R] [Finite ι] (hφ : Function.Injective φ) (D : ℕ) :
    ∃ s : Finset (ι → R), ∀ g : MvPolynomial ι L, g.totalDegree ≤ D →
      (∀ n ∈ s, MvPolynomial.eval (φ ∘ n) g = 0) → g = 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ s : Finset (ι → R), Module.finrank L (vanishing φ D s) = d :=
    ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, fun g hg h ↦ eq_zero_of_eval_integral φ hφ fun n ↦ ?_⟩
  have h₁ : vanishing φ D (insert n s) ≤ vanishing φ D s := by
    intro f hf
    exact (mem_vanishing φ).mpr fun i hi ↦
      (mem_vanishing φ).mp hf i (Finset.mem_insert_of_mem hi)
  have h₂ := Submodule.eq_of_le_of_finrank_le h₁
    (hs.le.trans (Nat.find_min' hex ⟨insert n s, rfl⟩))
  let f : MvPolynomial.restrictTotalDegree ι L D :=
    ⟨g, (MvPolynomial.mem_restrictTotalDegree ι D g).mpr hg⟩
  have hf : f ∈ vanishing φ D s := (mem_vanishing φ).mpr h
  rw [← h₂] at hf
  exact (mem_vanishing φ).mp hf n (Finset.mem_insert_self _ _)

end HilbertianFields.IntegralSpecialization
