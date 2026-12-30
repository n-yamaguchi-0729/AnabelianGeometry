/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria
import StacksFrontier.RingTheory.Flat.NonZeroDivisors
import StacksFrontier.RingTheory.Flat.SliceNonZeroDivisor

/-! # Cutting a flat algebra by a fibrewise regular element -/

universe u v

open IsLocalRing TensorProduct nonZeroDivisors Module.Flat

private theorem noetherianBaseOfFlatLocal
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] [IsNoetherianRing S] : IsNoetherianRing R := by
  let : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let e : Ideal R ↪o Ideal S :=
    { toFun := Ideal.map (algebraMap R S)
      inj' := Ideal.map_injective_of_faithfullyFlat
      map_rel_iff' := by
        intro I J
        change I.map (algebraMap R S) ≤ J.map (algebraMap R S) ↔ I ≤ J
        rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] }
  exact isNoetherian_mk (e.dual.wellFounded (inferInstance : IsNoetherian S S).wf)

private theorem regularOnResidueFibre
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (g : B) (p : Ideal A) [p.IsPrime]
    (hg : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
      (g ⊗ₜ[A] (1 : K)) ∈ nonZeroDivisors (B ⊗[A] K)) :
    (g ⊗ₜ[A] (1 : p.ResidueField)) ∈ (B ⊗[A] p.ResidueField)⁰ := by
  let K := AlgebraicClosure p.ResidueField
  let j := IsScalarTower.toAlgHom A p.ResidueField K
  let f := Algebra.TensorProduct.map (AlgHom.id A B) j
  have inj : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := B) j.toLinearMap j.injective
  apply mem_nonZeroDivisors_of_injective (f := f.toRingHom) inj
  change f (g ⊗ₜ[A] (1 : p.ResidueField)) ∈ (B ⊗[A] K)⁰
  rw [show f (g ⊗ₜ[A] (1 : p.ResidueField)) = g ⊗ₜ[A] (1 : K) by
    change g ⊗ₜ[A] j 1 = g ⊗ₜ[A] (1 : K)
    rw [map_one]]
  exact hg K

private theorem regularAfterLocalizing
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime q)]
    (g : B) (hg : (g ⊗ₜ[A] (1 : p.ResidueField)) ∈ (B ⊗[A] p.ResidueField)⁰) :
    Ideal.Quotient.mk ((maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)))
      (algebraMap B (Localization.AtPrime q) g) ∈ nonZeroDivisors _ := by
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q
  let C := B ⊗[A] p.ResidueField
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (maximalIdeal R)
  let i := IsLocalization.algebraTensorEquiv p.primeCompl R S p.ResidueField
  let j := (Algebra.TensorProduct.cancelBaseChange A B B S p.ResidueField).symm.trans
    (Algebra.TensorProduct.comm B S C)
  apply mem_nonZeroDivisors_of_injective (f := e.toRingEquiv.toRingHom) e.injective
  apply mem_nonZeroDivisors_of_injective (f := i.toRingEquiv.toRingHom) i.injective
  apply mem_nonZeroDivisors_of_injective (f := j.toRingEquiv.toRingHom) j.injective
  change j (algebraMap B S g ⊗ₜ[A] (1 : p.ResidueField)) ∈ (C ⊗[B] S)⁰
  have hj : j (algebraMap B S g ⊗ₜ[A] (1 : p.ResidueField)) =
      algebraMap C (C ⊗[B] S) (algebraMap B C g) := by
    rw [← IsScalarTower.algebraMap_apply B C (C ⊗[B] S), Algebra.TensorProduct.algebraMap_apply']
    rfl
  rw [hj]
  let : Module.Flat B S := IsLocalization.flat S q.primeCompl
  exact algebraMap_mem_nonZeroDivisors_of_flat (A := C) (B := C ⊗[B] S) hg

/-- Geometric fibre regularity suffices without a Noetherian hypothesis
on the base. At a prime of the source algebra, the localized base is
Noetherian by faithful flatness, so the local criterion 00MF applies. -/
public theorem Module.Flat.mem_nonZeroDivisors_and_flat_quotient_span_of_forall_isAlgClosed
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing B]
    [Module.Flat A B] (g : B)
    (hg : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
      (g ⊗ₜ[A] (1 : K)) ∈ nonZeroDivisors (B ⊗[A] K)) :
    g ∈ nonZeroDivisors B ∧ Module.Flat A (B ⧸ Ideal.span {g}) := by
  have localResult (q : Ideal B) [q.IsPrime] :
      algebraMap B (Localization.AtPrime q) g ∈ (Localization.AtPrime q)⁰ ∧
      Module.Flat A (LocalizedModule q.primeCompl (B ⧸ Ideal.span {g})) := by
    let p := q.under A
    let := Localization.AtPrime.algebraOfLiesOver p q
    let : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
      rw [Localization.AtPrime.algebraMap_eq (p := p) (P := q)]
      infer_instance
    let : IsNoetherianRing (Localization.AtPrime p) :=
      noetherianBaseOfFlatLocal (Localization.AtPrime p) (Localization.AtPrime q)
    have reg := regularAfterLocalizing p q g (regularOnResidueFibre g p hg)
    obtain ⟨h, flat⟩ :=
      mem_nonZeroDivisors_and_flat_quotient_span_singleton_of_mem_nonZeroDivisors_maximalIdeal
        (R := Localization.AtPrime p) (S := Localization.AtPrime q) reg
    refine ⟨h, (Stacks.Flatness.flat_localizedModule_quotient_iff q.primeCompl g).mp ?_⟩
    exact (Module.flat_iff_of_isLocalization (R := A) (Localization.AtPrime p)
      p.primeCompl _).mp flat
  constructor
  · apply mem_nonZeroDivisors_iff_left.mpr
    intro b hb
    refine eq_zero_of_localization b fun q _ => ?_
    apply mem_nonZeroDivisors_iff_left.mp (localResult q).1
    rw [← map_mul, hb, map_zero]
  · exact Module.flat_of_isLocalized_maximal B (B ⧸ Ideal.span {g})
      (fun q _ => LocalizedModule q.primeCompl (B ⧸ Ideal.span {g}))
      (fun q _ => LocalizedModule.mkLinearMap q.primeCompl _) fun q _ => (localResult q).2
