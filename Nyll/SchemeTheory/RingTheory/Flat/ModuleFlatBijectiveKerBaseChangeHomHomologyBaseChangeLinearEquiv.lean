/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Equalizer
import StacksFrontier.Algebra.Module.FlatComplexNakayama
import StacksFrontier.LinearAlgebra.TensorProduct.SubmoduleBaseChange

/-! # Flat base change for cycles and homology -/

public section

open TensorProduct

universe u

/-- Restrict the differential to cycles before extending scalars. Its image then
presents the boundary submodule in both complexes. -/
theorem Module.Flat.bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv
    {R : Type u} [CommRing R] (T : Type u) [CommRing T] [Algebra R T] [Module.Flat R T]
    {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P]
      [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hfg : g ∘ₗ f = 0) :
    let : AddCommGroup ↥(LinearMap.ker (g.baseChange T)) :=
      Submodule.addCommGroup (M := T ⊗[R] N) (LinearMap.ker (g.baseChange T))
    Function.Bijective (TwoChartCech.kerBaseChangeHom g T) ∧
    Nonempty
      (T ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[T]
        (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype)) ∧
    ((LinearMap.ker (g.baseChange T) ≤ LinearMap.range (f.baseChange T)) ↔
        Subsingleton (T ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker
          g).subtype))) ∧
    (Module.Finite R (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) →
        Module.Finite T (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype)) := by
  intro _
  have bij := TwoChartCech.kerBaseChangeHom_bijective_of_flat g T
  let cycles := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom g T) bij
  let d := f.codRestrict (LinearMap.ker g) fun x =>
    (LinearMap.range_le_ker_iff.mpr hfg) ⟨x, rfl⟩
  have after : LinearMap.range (f.baseChange T) ≤ LinearMap.ker (g.baseChange T) :=
    LinearMap.range_le_ker_iff.mpr (by
      rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_zero])
  let dT := (f.baseChange T).codRestrict (LinearMap.ker (g.baseChange T)) fun x =>
    after ⟨x, rfl⟩
  have square : cycles.toLinearMap ∘ₗ d.baseChange T = dT := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (TwoChartCech.kerBaseChangeHom g T (d.baseChange T x) : T ⊗[R] N) = f.baseChange T x
    rw [TwoChartCech.kerBaseChangeHom_apply_coe, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, show (LinearMap.ker g).subtype ∘ₗ d = f from rfl]
  let B := (LinearMap.range f).comap (LinearMap.ker g).subtype
  have relations : (LinearMap.range (B.subtype.baseChange T)).map cycles.toLinearMap =
      (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype := by
    have hd : LinearMap.range d = B := LinearMap.range_codRestrict _ _ _
    have hdT := congrArg LinearMap.range square
    rw [LinearMap.range_comp, LinearMap.range_baseChange, hd] at hdT
    rw [ArtinReesBaseChange.range_subtype_baseChange, hdT]
    exact LinearMap.range_codRestrict _ _ _
  let homology := (AlgebraTensorModule.tensorQuotientEquiv T R T B).trans
    (Submodule.Quotient.equiv _ _ cycles relations)
  refine ⟨bij, ⟨homology⟩, ?_, fun finite => Module.Finite.equiv homology⟩
  exact (Stacks.FlatComplexNakayama.subsingleton_homology_iff f g T).symm.trans
    homology.toEquiv.subsingleton_congr.symm
