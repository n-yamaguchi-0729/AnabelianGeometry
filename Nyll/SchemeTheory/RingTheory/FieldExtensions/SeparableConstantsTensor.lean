/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import StacksFrontier.RingTheory.GeometricallyIrreducible.Criteria
import StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.IrreducibilityDescent
import StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.SeparableTensor

/-! # Tensor products over a relatively separably closed field -/

public section

universe u v w

open scoped TensorProduct
open Stacks.Irreducibility.SeparableCriteria

/-- Embed the scalar extension into the domain obtained using a separable closure.
The extension is algebraic, so the resulting domain is already a field. -/
theorem Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range
    (k : Type u) (F : Type v) (K : Type w) [Field k] [Field F] [Field K] [Algebra k F]
    [Algebra k K] [Algebra.IsSeparable k K]
    (hsc : ∀ y : F, IsSeparable k y → y ∈ (algebraMap k F).range) :
    IsField (F ⊗[k] K) := by
  have hc : separableClosure k F = ⊥ := by
    apply bot_unique
    intro x hx
    exact IntermediateField.mem_bot.mpr (hsc x (mem_separableClosure_iff.mp hx))
  let : IsDomain (F ⊗[k] SeparableClosure k) := geomIrred_tensor_sep_isDomain k F hc
  let j : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
  let : IsDomain (F ⊗[k] K) :=
    Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id k F) j).toRingHom
      (injective_tensorProduct_map_id (R := F) j j.injective)
  exact Algebra.TensorProduct.isField_of_isAlgebraic k F K (.inr inferInstance)

/-- Split the scalar extension into a separable field extension followed by
a purely inseparable extension. Contract the prime nilradical along the
canonical reassociation of the two tensor products. -/
theorem Algebra.TensorProduct.nilradical_isPrime_of_isAlgebraic_of_forall_isSeparable_mem_range
    (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (hsc : ∀ y : L, IsSeparable K y → y ∈ (algebraMap K L).range) :
    (nilradical (L ⊗[K] Ω)).IsPrime := by
  let S := separableClosure K Ω
  let : IsDomain (L ⊗[K] S) :=
    (Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range
      K L S hsc).isDomain
  let swap := (Algebra.TensorProduct.comm K S L).toRingEquiv
  let : IsDomain (S ⊗[K] L) := Function.Injective.isDomain swap.toRingHom swap.injective
  let e := ((Algebra.TensorProduct.comm S (S ⊗[K] L) Ω).trans
    (Algebra.TensorProduct.cancelBaseChange K S S Ω L)).toRingEquiv.trans
      (Algebra.TensorProduct.comm K Ω L).toRingEquiv
  have transfer (B : Type max w v) [CommRing B] [IsDomain B] [Algebra S B]
      (f : L ⊗[K] Ω ≃+* B ⊗[S] Ω) : (nilradical (L ⊗[K] Ω)).IsPrime := by
    apply isPrime_nilradical_of_injective f.toRingHom f.injective
    exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      (irreducibleSpace_baseChange_purelyInseparable S B Ω)
  exact transfer (S ⊗[K] L) e.symm
