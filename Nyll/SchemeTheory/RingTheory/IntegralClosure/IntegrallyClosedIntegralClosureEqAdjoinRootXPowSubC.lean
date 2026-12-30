/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.TensorProduct.Quotient
public import StacksFrontier.RingTheory.GeometricallyNormal.TFAE
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootExtraction
import StacksFrontier.RingTheory.BaseChangeTransport

/-!
# Integral closure in a Kummer root algebra over the fraction field
-/

public section

open Polynomial
open scoped TensorProduct

private theorem exists_algebraMap_eq_of_isIntegral_tensorProduct
    (A K S : Type*) [CommRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing S] [Algebra A S] [Algebra.Smooth A S]
    (y : S ⊗[A] K) (hy : IsIntegral S y) :
    ∃ s : S, algebraMap S (S ⊗[A] K) s = y := by
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := A) (S := S) (B := K)).surjective ⟨y, hy⟩
  obtain ⟨s, hs⟩ := TensorProduct.exists_algebraMap_eq_toIntegralClosure
    (IsIntegrallyClosed.integralClosure_eq_bot A K) z
  exact ⟨s, hs.trans (congrArg Subtype.val hz)⟩

/-- Adjoining a Kummer root with unit coefficient and exponent commutes with taking integral
closure in the root algebra over the fraction field. -/
theorem IsIntegrallyClosed.integralClosure_eq_adjoin_root_X_pow_sub_C_of_isUnit
    {A K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (n : ℕ) (u : A) (hn : IsUnit (n : A)) (hu : IsUnit u) :
    integralClosure A (AdjoinRoot (X ^ n - C (algebraMap A K u) : K[X])) =
      Algebra.adjoin A {AdjoinRoot.root (X ^ n - C (algebraMap A K u) : K[X])} := by
  let p : A[X] := X ^ n - C u
  let q : K[X] := X ^ n - C (algebraMap A K u)
  have hq : q = p.map (algebraMap A K) := by
    simp only [p, q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  let f := (AdjoinRoot.baseChangeAlgEquiv A K p).trans
    (AdjoinRoot.algEquivOfEq K _ _ hq.symm)
  let e : AdjoinRoot p ⊗[A] K ≃ₐ[A] AdjoinRoot q :=
    (Algebra.TensorProduct.comm A (AdjoinRoot p) K).trans (f.restrictScalars A)
  let ψ : AdjoinRoot p →ₐ[A] AdjoinRoot q :=
    e.toAlgHom.comp (Algebra.TensorProduct.includeLeft (R := A))
  have hroot : ψ (AdjoinRoot.root p) = AdjoinRoot.root q := by
    change e (AdjoinRoot.root p ⊗ₜ[A] (1 : K)) = AdjoinRoot.root q
    simp only [e, f, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
      Algebra.TensorProduct.comm_tmul, AdjoinRoot.baseChangeAlgEquiv_tmul_root,
      AdjoinRoot.algEquivOfEq_root]
  have hrange : ψ.range = Algebra.adjoin A {AdjoinRoot.root q} := by
    rw [← Algebra.map_top, ← AdjoinRoot.adjoinRoot_eq_top, AlgHom.map_adjoin, Set.image_singleton,
      hroot]
  have hn0 : n ≠ 0 := fun h => hn.ne_zero (by rw [h, Nat.cast_zero])
  have : Algebra.Etale A (AdjoinRoot p) := by
    let g : AdjoinRoot (X ^ n - C (hu.unit : A)) ≃ₐ[A] AdjoinRoot p :=
      AdjoinRoot.algEquivOfEq A _ _ (by rw [hu.unit_spec])
    let := Stacks.Kummer.etale_adjoinRoot_unit hn hn0 hu.unit
    exact Algebra.Etale.of_equiv g
  have : Algebra.Smooth A (AdjoinRoot p) := inferInstance
  change integralClosure A (AdjoinRoot q) = Algebra.adjoin A {AdjoinRoot.root q}
  apply le_antisymm
  · intro x hx
    have hy : IsIntegral (AdjoinRoot p) (e.symm x) :=
      ((show IsIntegral A x from hx).map e.symm.toAlgHom).tower_top
    obtain ⟨s, hs⟩ := exists_algebraMap_eq_of_isIntegral_tensorProduct A K (AdjoinRoot p)
      (e.symm x) hy
    rw [← hrange]
    exact ⟨s, (congrArg e hs).trans (e.apply_symm_apply x)⟩
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, ← hroot]
    exact (AdjoinRoot.isIntegral_root' (monic_X_pow_sub_C u hn0)).map ψ
