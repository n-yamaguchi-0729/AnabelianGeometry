/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Flat.Basic

/-! # Galois invariants of an arbitrary scalar-extended algebra -/

public section

noncomputable section

open scoped TensorProduct

namespace Algebra.TensorProduct

universe u v w

/-- The fixed elements of a scalar extension of a commutative algebra along
a Galois field extension are the original elements. No finite dimension of
the field extension or the algebra is required. -/
theorem mem_range_includeRight_of_galoisFixed
    (k : Type u) (K : Type v) (A : Type w) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [IsGalois k K]
    (x : K ⊗[k] A)
    (h : ∀ σ : Gal(K/k), map σ.toAlgHom (AlgHom.id k A) x = x) :
    x ∈ (includeRight : A →ₐ[k] K ⊗[k] A).range := by
  classical
  let b := Module.Free.chooseBasis k A
  let B := b.baseChange K
  have hAction (σ : Gal(K/k)) (z : K ⊗[k] A) (i : Module.Free.ChooseBasisIndex k A) :
      B.repr (map σ.toAlgHom (AlgHom.id k A) z) i = σ (B.repr z i) := by
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      change (b.baseChange K).repr (map σ.toAlgHom (AlgHom.id k A) (c ⊗ₜ[k] a)) i =
        σ ((b.baseChange K).repr (c ⊗ₜ[k] a) i)
      rw [map_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
      simp only [AlgHom.id_apply, Algebra.smul_def, AlgEquiv.toAlgHom_apply,
        AlgEquiv.commutes, map_mul]
    | add y z hy hz =>
      simp only [map_add, add_apply, hy, hz]
  have hCoeff (i : Module.Free.ChooseBasisIndex k A) :
      B.repr x i ∈ Set.range (algebraMap k K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [← hAction, h σ]
  choose a ha using hCoeff
  let d : Module.Free.ChooseBasisIndex k A →₀ k :=
    Finsupp.onFinset (B.repr x).support a (fun i hi => by
      apply Finsupp.mem_support_iff.mpr
      rw [← ha i]
      exact fun hz => hi ((algebraMap k K).injective (hz.trans (map_zero _).symm)))
  let y := b.repr.symm d
  refine ⟨y, ?_⟩
  apply B.repr.injective
  ext i
  change (b.baseChange K).repr (1 ⊗ₜ[k] y) i = B.repr x i
  rw [Module.Basis.baseChange_repr_tmul]
  have hy : b.repr y i = a i := by
    change b.repr (b.repr.symm d) i = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [hy, Algebra.smul_def, mul_one]
  exact ha i

/-- A homomorphism of scalar-extended algebras whose values on original
elements are Galois invariant restricts to a homomorphism over the base. -/
theorem exists_algHom_of_galoisFixed_includeRight
    (k : Type u) (K : Type v) (A B : Type w)
    [Field k] [Field K] [CommRing A] [CommRing B]
    [Algebra k K] [Algebra k A] [Algebra k B] [IsGalois k K]
    (f : K ⊗[k] A →ₐ[k] K ⊗[k] B)
    (h : ∀ (a : A) (σ : Gal(K/k)),
      map σ.toAlgHom (AlgHom.id k B) (f (includeRight a)) = f (includeRight a)) :
    ∃ g : A →ₐ[k] B, ∀ a, includeRight (g a) = f (includeRight a) := by
  have hRange (a : A) : ∃ b : B, includeRight b = f (includeRight a) :=
    mem_range_includeRight_of_galoisFixed k K B (f (includeRight a)) (h a)
  choose g hg using hRange
  let i : B →ₐ[k] K ⊗[k] B := includeRight
  have hi : Function.Injective i := includeRight_injective (algebraMap k K).injective
  refine ⟨{ toFun := g
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, hg⟩
  · apply hi
    change includeRight (g 1) = i 1
    rw [hg, map_one, map_one, map_one]
  · intro a a'
    apply hi
    change includeRight (g (a * a')) = i (g a * g a')
    rw [map_mul i, hg, map_mul, map_mul]
    exact congrArg₂ (· * ·) (hg a).symm (hg a').symm
  · apply hi
    change includeRight (g 0) = i 0
    rw [hg, map_zero, map_zero, map_zero]
  · intro a a'
    apply hi
    change includeRight (g (a + a')) = i (g a + g a')
    rw [map_add i, hg, map_add, map_add]
    exact congrArg₂ (· + ·) (hg a).symm (hg a').symm
  · intro r
    apply hi
    change includeRight (g (algebraMap k A r)) = i (algebraMap k B r)
    rw [hg, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]

end Algebra.TensorProduct
