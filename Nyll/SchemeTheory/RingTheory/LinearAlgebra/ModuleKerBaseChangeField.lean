/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import StacksFrontier.RingTheory.Flat.ShortExact
import Mathlib.RingTheory.Flat.Equalizer
import StacksFrontier.RingTheory.Flat.DegreewiseChase

/-!
# Kernels after base change to a field
-/

@[expose] public section

universe u v

open TensorProduct

private theorem exact_baseChange_tower_iff
    {R S T X Y Z : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) :
    Function.Exact ((f.baseChange S).baseChange T) ((g.baseChange S).baseChange T) ↔
      Function.Exact (f.baseChange T) (g.baseChange T) := by
  rw [LinearMap.baseChange_baseChange, LinearMap.baseChange_baseChange, ← LinearMap.comp_assoc,
    LinearEquiv.precomp_exact_iff_exact, LinearEquiv.postcomp_exact_iff_exact,
    LinearEquiv.conj_symm_exact_iff_exact]

private theorem rTensor_kernel_of_flat_cokernel
    {S : Type u} [CommRing S] {M N : Type v}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] [Module.Flat S N]
    (d : M →ₗ[S] N) [Module.Flat S (N ⧸ LinearMap.range d)]
    (L : Type u) [CommRing L] [Algebra S L] :
    Function.Injective ((LinearMap.ker d).subtype.rTensor L) ∧
      Function.Exact ((LinearMap.ker d).subtype.rTensor L) (d.rTensor L) :=
  StacksDraft.DegreewiseChase.injective_and_exact_rTensor_ker_of_flat_cokernel
    (LinearMap.ker d).injective_subtype (LinearMap.exact_subtype_ker_map d)
    (LinearMap.exact_map_mkQ_range d) (LinearMap.range d).mkQ_surjective L

/-- At a field-valued point where the base-changed sequence is exact at the middle module,
the kernel of the first map commutes with scalar extension. -/
theorem Module.ker_baseChange_field_of_subsingleton_H1_of_projective
    (R : Type u) [CommRing R]
    {C0 C1 C2 : Type v} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [AddCommGroup C2] [Module R C2]
    [Module.Finite R C1] [Module.Projective R C1] [Module.Finite R C2] [Module.Projective R C2]
    (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) (hdd : d1 ∘ₗ d0 = 0)
    (K : Type u) [Field K] [Algebra R K]
    (hH1 : LinearMap.ker (d1.baseChange K) ≤ LinearMap.range (d0.baseChange K)) :
    LinearMap.range ((LinearMap.ker d0).subtype.baseChange K) = LinearMap.ker (d0.baseChange K) ∧
      Function.Injective ((LinearMap.ker d0).subtype.baseChange K) := by
  let p := RingHom.ker (algebraMap R K)
  let : p.IsPrime := RingHom.ker_isPrime _
  let S := Localization.AtPrime p
  let κ := p.ResidueField
  have hp : p.primeCompl ≤ (IsUnit.submonoid K).comap (algebraMap R K) := by
    intro r hr
    exact isUnit_iff_ne_zero.mpr (fun h => hr (RingHom.mem_ker.mpr h))
  let lift : κ →+* K := Ideal.ResidueField.lift p (algebraMap R K) le_rfl hp
  let : Algebra κ K := lift.toAlgebra
  let : Algebra S K := (lift.comp (algebraMap S κ)).toAlgebra
  let : IsScalarTower S κ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R K r = lift (algebraMap S κ (algebraMap R S r))
    rw [← IsScalarTower.algebraMap_apply R S κ, Ideal.ResidueField.lift_algebraMap]
  let e₀ := d0.baseChange S
  let e₁ := d1.baseChange S
  have hcomp (A : Type u) [CommRing A] [Algebra R A] :
      d1.baseChange A ∘ₗ d0.baseChange A = 0 := by
    rw [← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]
  have hexK : Function.Exact (d0.baseChange K) (d1.baseChange K) :=
    LinearMap.exact_of_comp_eq_zero_of_ker_le_range (hcomp K) hH1
  have hexκ : Function.Exact (e₀.baseChange κ) (e₁.baseChange κ) :=
    Module.FaithfullyFlat.lTensor_reflects_exact κ K (e₀.baseChange κ) (e₁.baseChange κ)
      ((exact_baseChange_tower_iff (S := κ) (T := K) e₀ e₁).mpr
        ((exact_baseChange_tower_iff (S := S) (T := K) d0 d1).mpr hexK))
  let : Module.Free S (S ⊗[R] C1) := Module.free_of_flat_of_isLocalRing
  let : Module.Free S (S ⊗[R] C2) := Module.free_of_flat_of_isLocalRing
  let I := LinearMap.range e₀
  let d : (S ⊗[R] C1) ⧸ I →ₗ[S] S ⊗[R] C2 :=
    I.liftQ e₁ (LinearMap.range_le_ker_iff.mpr (hcomp S))
  have hd : d ∘ₗ I.mkQ = e₁ := I.liftQ_mkQ _ _
  have hdκ : Function.Injective (d.lTensor κ) :=
    (LinearMap.lTensor_inj_iff_rTensor_inj κ d).mpr
      ((StacksDraft.DegreewiseChase.exact_rTensor_iff_injective_rTensor I.mkQ_surjective
        (LinearMap.exact_map_mkQ_range e₀) hd κ).mp
        ((LinearMap.rTensor_exact_iff_lTensor_exact κ).mpr hexκ))
  have : Module.Projective S ((S ⊗[R] C1) ⧸ I) := by
    obtain ⟨r, hr⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective d).mpr hdκ
    exact Module.Projective.of_split _ _ hr
  obtain ⟨injectiveS, exactS⟩ := rTensor_kernel_of_flat_cokernel e₀ K
  let i := (LinearMap.ker d0).subtype
  let e : S ⊗[R] LinearMap.ker d0 ≃ₗ[S] LinearMap.ker e₀ := LinearMap.tensorKerEquiv S S d0
  have compS : (LinearMap.ker e₀).subtype ∘ₗ e.toLinearMap = i.baseChange S := by
    refine LinearMap.ext fun x => ?_
    change (LinearMap.tensorKerEquiv S S d0 x : S ⊗[R] C0) = i.baseChange S x
    rw [LinearMap.tensorKerEquiv_apply, LinearMap.tensorKer_coe, LinearMap.baseChange_eq_lTensor]
  have compK : (LinearMap.ker e₀).subtype.baseChange K ∘ₗ
      (e.baseChange S K _ _).toLinearMap = (i.baseChange S).baseChange K := by
    rw [LinearEquiv.coe_baseChange, ← LinearMap.baseChange_comp, compS]
  have exactK : Function.Exact ((i.baseChange S).baseChange K) (e₀.baseChange K) := by
    rw [← compK, LinearEquiv.precomp_exact_iff_exact]
    exact (LinearMap.rTensor_exact_iff_lTensor_exact K).mp exactS
  have injectiveK : Function.Injective ((i.baseChange S).baseChange K) := by
    rw [← compK, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.injective_comp]
    exact (LinearMap.lTensor_inj_iff_rTensor_inj K _).mpr injectiveS
  refine ⟨((exact_baseChange_tower_iff (S := S) (T := K) i d0).mp exactK).linearMap_ker_eq.symm, ?_⟩
  simpa only [LinearMap.baseChange_baseChange, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_injective, EquivLike.injective_comp] using injectiveK
