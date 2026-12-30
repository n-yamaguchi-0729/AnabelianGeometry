/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatKerLeRangeIsMaximalKerBaseChangeQuotientLeRange
import StacksFrontier.Algebra.Module.FlatComplexBaseChange

/-!
# Projective initial kernels from exactness on all field fibres
-/

@[expose] public section

universe u

open TensorProduct

theorem
  Module.Flat.projective_ker_and_bijective_kerBaseChangeHom_of_forall_ker_baseChange_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype))
    (hfib : ∀ (K : Type u) [Field K] [Algebra R K] (i : ℕ),
      LinearMap.ker ((d (i + 1)).baseChange K) ≤ LinearMap.range ((d i).baseChange K)) :
    Module.Projective R (LinearMap.ker (d 0)) ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (i : ℕ),
        LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A) := by
  have hExact (i : ℕ) : Function.Exact (d i) (d (i + 1)) := by
    apply LinearMap.exact_of_comp_eq_zero_of_ker_le_range (hdd i)
    apply Module.Flat.ker_le_range_of_forall_isMaximal_ker_baseChange_quotient_le_range
      C d hdd n hbd hfin
    intro m _ j
    let _ := Ideal.Quotient.field m
    exact hfib (R ⧸ m) j
  obtain ⟨hFlat, hBaseChange⟩ := StacksDraft.FlatComplex.universallyExact.{u, u, u} d n
    (fun i hi => hbd i hi.le) 0 (fun i _ => hExact i)
  refine ⟨?_, ?_, fun A _ _ i => (LinearMap.exact_iff.mp ((hBaseChange A).1 i i.zero_le)).le⟩
  · have : Module.Flat R (LinearMap.ker (d 0)) := hFlat
    let _ := hfin0
    have : Module.FinitePresentation R (LinearMap.ker (d 0)) :=
      Module.finitePresentation_of_finite R _
    exact Module.Flat.projective_of_finitePresentation
  · intro A _ _
    obtain ⟨-, hInjective, hRange⟩ := hBaseChange A
    constructor
    · intro x y hxy
      exact hInjective (congrArg Subtype.val hxy)
    · intro y
      have hy : (y : A ⊗[R] C 0) ∈ LinearMap.ker ((d 0).lTensor A) := y.property
      rw [← hRange] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
