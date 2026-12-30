/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.RingTheory.Smooth.CotangentAtMaximalIdeal
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Derivation.ToSquareZero

/-!
# Lifts from an augmented algebra to a trivial square-zero extension
-/

public section

universe u v x

/-- A linear map out of the conormal module determines a unique lift of the augmentation. -/
theorem AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap
    {𝒪 : Type u} [CommRing 𝒪] {R : Type v} [CommRing R] [Algebra 𝒪 R] (πR : R →ₐ[𝒪] 𝒪)
    {N : Type x} [AddCommGroup N] [Module 𝒪 N] [Module 𝒪ᵐᵒᵖ N] [IsCentralScalar 𝒪 N]
    (f : (RingHom.ker πR.toRingHom).Cotangent →ₗ[𝒪] N) :
    ∃! ψ : R →ₐ[𝒪] TrivSqZeroExt 𝒪 N, (∀ r : R, (ψ r).fst = πR r) ∧
      ∀ a : RingHom.ker πR.toRingHom,
        (ψ (a : R)).snd = f ((RingHom.ker πR.toRingHom).toCotangent a) := by
  let I := RingHom.ker πR.toRingHom
  have hπ (c : 𝒪) : πR (algebraMap 𝒪 R c) = c := by
    rw [πR.commutes, Algebra.algebraMap_self_apply]
  let e : (R ⧸ I) ≃ₐ[𝒪] 𝒪 := Ideal.quotientKerAlgEquivOfSurjective (f := πR)
    (fun c => ⟨algebraMap 𝒪 R c, hπ c⟩)
  have he (r : R) : e (Ideal.Quotient.mk I r) = πR r :=
    Ideal.quotientKerAlgEquivOfSurjective_mk _ r
  let σ := (Algebra.ofId 𝒪 R).comp e.toAlgHom
  have hσ (c : R ⧸ I) : Ideal.Quotient.mk I (σ c) = c := by
    apply e.injective
    rw [he]
    exact hπ (e c)
  have hmem (r : R) : r - algebraMap 𝒪 R (πR r) ∈ I := by
    change πR (r - algebraMap 𝒪 R (πR r)) = 0
    rw [map_sub, hπ, sub_self]
  let d := cotangentDerivationOfSection σ hσ
  have hd (r : R) : d r = I.toCotangent ⟨_, hmem r⟩ := by
    refine (cotangentDerivationOfSection_apply σ hσ r).trans ?_
    apply congrArg I.toCotangent
    apply Subtype.ext
    change r - algebraMap 𝒪 R (e (Ideal.Quotient.mk I r)) = r - algebraMap 𝒪 R (πR r)
    rw [he]
  have hscalar (r : R) (m : I.Cotangent) : r • m = πR r • m := by
    have h := Ideal.Cotangent.smul_eq_zero_of_mem (hmem r) m
    rw [sub_smul, algebraMap_smul] at h
    exact sub_eq_zero.mp h
  let E := TrivSqZeroExt 𝒪 N
  let J := TrivSqZeroExt.kerIdeal 𝒪 N
  let g : R →ₐ[𝒪] E := (TrivSqZeroExt.inlAlgHom 𝒪 𝒪 N).comp πR
  let : Algebra R E := g.toRingHom.toAlgebra
  have : IsScalarTower 𝒪 R E := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let fJ : I.Cotangent →ₗ[R] J := {
    toFun m := ⟨TrivSqZeroExt.inr (f m), rfl⟩
    map_add' m n := by
      apply Subtype.ext
      change TrivSqZeroExt.inr (f (m + n)) =
        TrivSqZeroExt.inr (f m) + (TrivSqZeroExt.inr (f n) : E)
      rw [map_add, TrivSqZeroExt.inr_add]
    map_smul' r m := by
      apply Subtype.ext
      change TrivSqZeroExt.inr (f (r • m)) =
        TrivSqZeroExt.inl (πR r) * (TrivSqZeroExt.inr (f m) : E)
      rw [hscalar, map_smul, TrivSqZeroExt.inl_mul_inr] }
  let ψ := liftOfDerivationToSquareZero J (TrivSqZeroExt.kerIdeal_sq 𝒪 N) (fJ.compDer d)
  have hsnd (r : R) : (ψ r).snd = f (d r) := by
    change ((TrivSqZeroExt.inr (f (d r)) : E) + TrivSqZeroExt.inl (πR r)).snd = _
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl, add_zero]
  have hdI (a : I) : d a = I.toCotangent a := by
    rw [hd]
    apply congrArg I.toCotangent
    apply Subtype.ext
    change (a : R) - algebraMap 𝒪 R (πR a) = a
    have ha : πR a = 0 := RingHom.mem_ker.mp a.property
    rw [ha, map_zero, sub_zero]
  have hfst (r : R) : (ψ r).fst = πR r := by
    change ((TrivSqZeroExt.inr (f (d r)) : E) + TrivSqZeroExt.inl (πR r)).fst = _
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inl, zero_add]
  refine ⟨ψ, ⟨hfst, fun a => (hsnd a).trans (congrArg f (hdI a))⟩, ?_⟩
  intro ψ' hψ'
  apply AlgHom.ext
  intro r
  apply TrivSqZeroExt.ext ((hψ'.1 r).trans (hfst r).symm)
  let a : I := ⟨r - algebraMap 𝒪 R (πR r), hmem r⟩
  have heq := (hψ'.2 a).trans (congrArg f (hd r).symm)
  change (ψ' (r - algebraMap 𝒪 R (πR r))).snd = f (d r) at heq
  rw [map_sub, TrivSqZeroExt.snd_sub, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.snd_inl, sub_zero] at heq
  exact heq.trans (hsnd r).symm

/-- The second component of a lift of the augmentation factors through the conormal module. -/
theorem AlgHom.exists_cotangent_linearMap_of_fst_eq
    {𝒪 : Type u} [CommRing 𝒪] {R : Type v} [CommRing R] [Algebra 𝒪 R] (πR : R →ₐ[𝒪] 𝒪)
    {N : Type x} [AddCommGroup N] [Module 𝒪 N] [Module 𝒪ᵐᵒᵖ N] [IsCentralScalar 𝒪 N]
    (ψ : R →ₐ[𝒪] TrivSqZeroExt 𝒪 N) (hψ : ∀ r : R, (ψ r).fst = πR r) :
    ∃ f : (RingHom.ker πR.toRingHom).Cotangent →ₗ[𝒪] N,
      ∀ a : RingHom.ker πR.toRingHom,
        (ψ (a : R)).snd = f ((RingHom.ker πR.toRingHom).toCotangent a) := by
  let I := RingHom.ker πR.toRingHom
  let J := TrivSqZeroExt.kerIdeal 𝒪 N
  have hIJ : I ≤ J.comap ψ := by
    intro r hr
    change (ψ r).fst = 0
    exact (hψ r).trans (RingHom.mem_ker.mp hr)
  let q : J →ₗ[𝒪] J.Cotangent := J.toCotangent.restrictScalars 𝒪
  have hq : Function.Bijective q := by
    refine ⟨?_, J.toCotangent_surjective⟩
    intro a b hab
    apply Subtype.ext
    have h := J.toCotangent_eq.mp hab
    rw [TrivSqZeroExt.kerIdeal_sq, Ideal.mem_bot] at h
    exact sub_eq_zero.mp h
  let e := LinearEquiv.ofBijective q hq
  let proj : J →ₗ[𝒪] N := (TrivSqZeroExt.sndHom 𝒪 N).comp (J.restrictScalars 𝒪).subtype
  refine ⟨proj.comp (e.symm.toLinearMap.comp (Ideal.mapCotangent I J ψ hIJ)), ?_⟩
  intro a
  change _ = proj (e.symm (Ideal.mapCotangent I J ψ hIJ (I.toCotangent a)))
  rw [Ideal.mapCotangent_toCotangent]
  exact (congrArg proj (e.symm_apply_apply ⟨ψ a, hIJ a.property⟩)).symm
