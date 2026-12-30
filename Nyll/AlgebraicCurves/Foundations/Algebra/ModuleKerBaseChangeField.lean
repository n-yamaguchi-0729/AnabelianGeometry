/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Foundations.HomologicalAlgebra.ModuleMumfordTruncation
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleKerBaseChangeField

/-! # Cycles on field fibres with vanishing first cohomology -/

@[expose] public section

universe u

open scoped TensorProduct
open TwoChartCech Module.FiniteReplacement

theorem Module.cycleEquiv_field_of_subsingleton_H1
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype))
    (K : Type u) [Field K] [Algebra R K]
    (hH1 : LinearMap.ker ((d 1).baseChange K) ≤ LinearMap.range ((d 0).baseChange K)) :
    ∃ e : K ⊗[R] (d 0).ker ≃ₗ[K] ((d 0).baseChange K).ker,
      ∀ x, (e x).val = (d 0).ker.subtype.baseChange K x := by
  obtain ⟨_, _, P, q, _, _, square, model⟩ :=
    Module.exists_mumfordTruncation_of_flat_complex R C d hdd n hbdd hfin0 hfin
  obtain ⟨lift, image, mono⟩ := model K
  have exactAt := Module.ker_baseChange_field_of_subsingleton_H1_of_projective
    R _ q square K (lift hH1)
  have h : Function.Bijective (kerBaseChangeHom (d 0) K) :=
    ⟨(onInclusion _ _).mp (mono exactAt.2), (onRange _ _).mp (image exactAt.1)⟩
  exact ⟨LinearEquiv.ofBijective _ h, fun x => kerBaseChangeHom_apply_coe _ _ x⟩

theorem Module.ker_baseChange_field_of_subsingleton_H1
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype))
    (K : Type u) [Field K] [Algebra R K]
    (hH1 : LinearMap.ker ((d 1).baseChange K) ≤ LinearMap.range ((d 0).baseChange K)) :
    LinearMap.range ((LinearMap.ker (d 0)).subtype.baseChange K) = LinearMap.ker ((d 0).baseChange
      K) ∧
      Function.Injective ((LinearMap.ker (d 0)).subtype.baseChange K) := by
  obtain ⟨e, he⟩ := Module.cycleEquiv_field_of_subsingleton_H1 R C d hdd n hbdd hfin0 hfin K hH1
  have factor : (d 0).ker.subtype.baseChange K =
      ((d 0).baseChange K).ker.subtype ∘ₗ e.toLinearMap := LinearMap.ext fun x => (he x).symm
  rw [factor]
  refine ⟨?_, Subtype.val_injective.comp e.injective⟩
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top,
    Submodule.range_subtype]
