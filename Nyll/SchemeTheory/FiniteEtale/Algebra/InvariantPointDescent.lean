/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TotallySplit

/-! # Invariant maps of geometric points of an étale algebra -/

public section

open scoped TensorProduct

namespace SchemeTheory.InvariantPointDescent

variable {k Ω A : Type*} [Field k] [Field Ω] [CommRing A] [Algebra k Ω] [Algebra k A]

local notation "V" => Ω ⊗[k] A
local notation "Points" => A →ₐ[k] Ω

section Evaluation

variable [Algebra.Etale k A] [IsSepClosed Ω]

private noncomputable def pointIndex : Points ≃ PrimeSpectrum V :=
  (Algebra.TensorProduct.liftEquivRight k Ω A Ω).trans
    (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω V)

/-- Split scalar extension evaluated at all geometric points. -/
noncomputable def evalEquiv : V ≃ₐ[Ω] (Points → Ω) :=
  (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω V).trans
    (AlgEquiv.piCongrLeft' Ω (fun _ : PrimeSpectrum V => Ω) pointIndex.symm)

theorem evalEquiv_apply (x : V) (p : Points) :
    evalEquiv x p = (Algebra.TensorProduct.liftEquivRight k Ω A Ω p) x := by
  let q := Algebra.TensorProduct.liftEquivRight k Ω A Ω p
  let b : PrimeSpectrum Ω := ⊥
  have hq : b.comap q = Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω V q := rfl
  change Algebra.FormallyEtale.equivPiOfIsSepClosed Ω V x
    (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω V q) = q x
  rw [← hq, Algebra.FormallyEtale.equivPiOfIsSepClosed_comap,
    Algebra.FormallyEtale.equivPiOfIsSepClosed_self_apply]

@[simp] theorem evalEquiv_tmul (x : Ω) (a : A) (p : Points) :
    evalEquiv (x ⊗ₜ[k] a) p = x * p a := by
  rw [evalEquiv_apply]
  simp only [Algebra.TensorProduct.liftEquivRight, Algebra.ofId_self, Equiv.coe_fn_mk,
      Algebra.TensorProduct.lift_tmul, AlgHom.coe_id, id_eq]

end Evaluation

private def scalarGalois (σ : Ω ≃ₐ[k] Ω) : V →ₐ[k] V :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)

private theorem scalarGalois_tmul (σ : Ω ≃ₐ[k] Ω) (x : Ω) (a : A) :
    scalarGalois σ (x ⊗ₜ[k] a) = σ x ⊗ₜ[k] a :=
  Algebra.TensorProduct.map_tmul _ _ _ _

private theorem evalEquiv_scalarGalois [Algebra.Etale k A] [IsSepClosed Ω]
    (σ : Ω ≃ₐ[k] Ω) (x : V) (p : Points) :
    evalEquiv (scalarGalois σ x) p = σ (evalEquiv x (σ.symm.toAlgHom.comp p)) := by
  induction x using TensorProduct.inductionOn with
  | tmul x a =>
    rw [scalarGalois_tmul, evalEquiv_tmul, evalEquiv_tmul]
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_mul, AlgEquiv.apply_symm_apply]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

private theorem basis_repr_scalarGalois {ι : Type*} (b : Module.Basis ι k A)
    (σ : Ω ≃ₐ[k] Ω) (x : V) (i : ι) :
    (b.baseChange Ω).repr (scalarGalois σ x) i = σ ((b.baseChange Ω).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul x a =>
    rw [scalarGalois_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    simp only [Algebra.smul_def, AlgEquiv.commutes, map_mul]
  | add x y hx hy =>
    simp only [map_add, add_apply, hx, hy]

private def scalarInclusion : A →ₐ[k] V := Algebra.TensorProduct.includeRight

private theorem scalarInclusion_injective :
    Function.Injective (scalarInclusion (k := k) (Ω := Ω) (A := A)) :=
  Algebra.TensorProduct.includeRight_injective (R := k) (A := Ω) (B := A)
    (algebraMap k Ω).injective

/-- Geometric points separate elements of a finite étale algebra. -/
theorem ext_of_point_evaluations [Algebra.Etale k A] [IsSepClosed Ω]
    {x y : A} (h : ∀ p : Points, p x = p y) : x = y := by
  apply scalarInclusion_injective (k := k) (Ω := Ω) (A := A)
  apply (evalEquiv (k := k) (Ω := Ω) (A := A)).injective
  funext p
  change evalEquiv (1 ⊗ₜ[k] x) p = evalEquiv (1 ⊗ₜ[k] y) p
  simpa only [evalEquiv_tmul, one_mul] using h p

private theorem mem_range_scalarInclusion_of_fixed [Module.Finite k A] [IsGalois k Ω]
    (x : V) (hx : ∀ σ : Ω ≃ₐ[k] Ω, scalarGalois σ x = x) :
    x ∈ (scalarInclusion (A := A) (Ω := Ω)).range := by
  classical
  let b := Module.finBasis k A
  have hcoeff (i : Fin (Module.finrank k A)) :
      (b.baseChange Ω).repr x i ∈ Set.range (algebraMap k Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [← basis_repr_scalarGalois b σ x i, hx σ]
  choose a ha using hcoeff
  let y := b.repr.symm (Finsupp.equivFunOnFinite.symm a)
  refine ⟨y, ?_⟩
  apply (b.baseChange Ω).repr.injective
  ext i
  change (b.baseChange Ω).repr (1 ⊗ₜ[k] y) i = (b.baseChange Ω).repr x i
  rw [Module.Basis.baseChange_repr_tmul]
  have hy : b.repr y i = a i := by
    change b.repr (b.repr.symm (Finsupp.equivFunOnFinite.symm a)) i = a i
    rw [LinearEquiv.apply_symm_apply]
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply a) i
  rw [hy, Algebra.smul_def, mul_one]
  exact ha i

private def pointPullback {H : Type*} (f : Points → H) : (H → k) →ₐ[k] (Points → Ω) :=
  AlgHom.pi fun p => (Algebra.ofId k Ω).comp (Pi.evalAlgHom k (fun _ : H => k) (f p))

/-- A Galois-invariant function on geometric points induces pullback of scalar-valued functions
into the original finite étale algebra. -/
theorem exists_pullback_of_invariant [Algebra.Etale k A] [Module.Finite k A]
    [IsSepClosed Ω] [IsGalois k Ω] {H : Type*} (f : Points → H)
    (hf : ∀ (σ : Ω ≃ₐ[k] Ω) (p : Points), f (σ.toAlgHom.comp p) = f p) :
    ∃ g : (H → k) →ₐ[k] A, ∀ (a : H → k) (p : Points),
      p (g a) = algebraMap k Ω (a (f p)) := by
  let e : V ≃ₐ[Ω] (Points → Ω) := evalEquiv
  let i : A →ₐ[k] V := scalarInclusion
  let v : (H → k) →ₐ[k] V := (e.symm.toAlgHom.restrictScalars k).comp (pointPullback f)
  have hv (a : H → k) (p : Points) : e (v a) p = algebraMap k Ω (a (f p)) := by
    change e (e.symm (pointPullback f a)) p = _
    exact congrFun (e.apply_symm_apply (pointPullback f a)) p
  have hv_mem (a : H → k) : v a ∈ i.range := by
    apply mem_range_scalarInclusion_of_fixed
    intro σ
    apply e.injective
    ext p
    change evalEquiv (scalarGalois σ (v a)) p = e (v a) p
    rw [evalEquiv_scalarGalois]
    change σ (e (v a) (σ.symm.toAlgHom.comp p)) = e (v a) p
    rw [hv, hv, hf, AlgEquiv.commutes]
  let j := AlgEquiv.ofInjective i (scalarInclusion_injective (k := k) (Ω := Ω) (A := A))
  let g := j.symm.toAlgHom.comp (v.codRestrict i.range hv_mem)
  refine ⟨g, fun a p => ?_⟩
  have hvg : i (g a) = v a := by
    change ((j (j.symm (v.codRestrict i.range hv_mem a)) : i.range) : V) = v a
    exact congrArg Subtype.val (j.apply_symm_apply (v.codRestrict i.range hv_mem a))
  calc
    p (g a) = e (i (g a)) p := by
      change p (g a) = evalEquiv (1 ⊗ₜ[k] g a) p
      rw [evalEquiv_tmul, one_mul]
    _ = algebraMap k Ω (a (f p)) := by rw [hvg, hv]

end SchemeTheory.InvariantPointDescent
