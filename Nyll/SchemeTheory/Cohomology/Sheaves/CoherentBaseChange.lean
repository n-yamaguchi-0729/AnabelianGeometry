/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

public import Mathlib.RingTheory.Flat.Equalizer

/-!
# Scalar extension of two-term presentations

The comparison for cycles makes sense for arbitrary modules. We use it
for both finite free presentations and the Čech differential on sections.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace CoherentBaseChange

variable {R : Type u} [CommRing R]

/-- Realize the tensor-kernel map with the ordinary inclusion as its
underlying linear map. This also works for nonflat algebras. -/
def extendCycles {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (A : Type w) [CommRing A] [Algebra R A] :
    A ⊗[R] LinearMap.ker f →ₗ[A] LinearMap.ker (f.baseChange A) :=
  LinearMap.codRestrict _ ((LinearMap.ker f).subtype.baseChange A) fun z => by
    rw [LinearMap.mem_ker, LinearMap.baseChange_eq_lTensor,
      LinearMap.baseChange_eq_lTensor, ← LinearMap.tensorKer_coe A A f z]
    exact (LinearMap.tensorKer A A f z).property

/-- A map between two finite free modules, with both sets of instances
available to scalar extension. -/
structure TwoTermComplex (R : Type u) [CommRing R] where
  /-- The module in degree 0. -/
  C0 : Type v
  /-- The additive group in degree 0. -/
  [C0_addCommGroup : AddCommGroup C0]
  /-- The scalar action in degree 0. -/
  [C0_module : Module R C0]
  /-- Finite generation in degree 0. -/
  [C0_finite : Module.Finite R C0]
  /-- Freeness in degree 0. -/
  [C0_free : Module.Free R C0]
  /-- The module in degree 1. -/
  C1 : Type v
  /-- The additive group in degree 1. -/
  [C1_addCommGroup : AddCommGroup C1]
  /-- The scalar action in degree 1. -/
  [C1_module : Module R C1]
  /-- Finite generation in degree 1. -/
  [C1_finite : Module.Finite R C1]
  /-- Freeness in degree 1. -/
  [C1_free : Module.Free R C1]
  /-- The differential from degree zero to degree one. -/
  d : C0 →ₗ[R] C1

namespace TwoTermComplex

attribute [instance] C0_addCommGroup C1_addCommGroup C0_module C1_module
attribute [instance] C0_free C1_free C0_finite C1_finite

variable (G : TwoTermComplex.{u, v} R)

/-- The kernel after scalar extension to A. -/
abbrev H0 (A : Type w) [CommRing A] [Algebra R A] : Submodule A (A ⊗[R] G.C0) :=
  (G.d.baseChange A).ker

/-- The cokernel after scalar extension to A. -/
abbrev H1 (A : Type w) [CommRing A] [Algebra R A] :=
  (A ⊗[R] G.C1) ⧸ (G.d.baseChange A).range

/-- Dimension of degree-zero cohomology on the fibre. -/
def fibreH0 (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField (G.H0 𝔭.asIdeal.ResidueField)

/-- Dimension of degree-one cohomology on the fibre. -/
def fibreH1 (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField (G.H1 𝔭.asIdeal.ResidueField)

/-- The alternating sum of the two module ranks. -/
def chi : ℤ := Int.ofNat (Module.finrank R G.C0) - Int.ofNat (Module.finrank R G.C1)

/-- The canonical map from the extended kernel to the kernel after base change. -/
def kerBaseChangeHom (A : Type w) [CommRing A] [Algebra R A] :
    A ⊗[R] (LinearMap.ker G.d) →ₗ[A] G.H0 A :=
  extendCycles G.d A

theorem kerBaseChangeHom_apply_coe (A : Type w) [CommRing A] [Algebra R A]
    (x : A ⊗[R] (LinearMap.ker G.d)) :
    (G.kerBaseChangeHom A x : A ⊗[R] G.C0) = (LinearMap.ker G.d).subtype.baseChange A x :=
  rfl

end TwoTermComplex

end CoherentBaseChange
