/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Evaluation avoiding finitely many zero loci
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.FieldTheory.Proofs
namespace Algebra_exists_algHom_forall_apply_ne_zero_of_finiteType_of_isAlgClosed

/-- A finite family of nonzero elements of a finite-type domain over an algebraically closed
field admits a common evaluation at which each element is nonzero. -/
theorem _root_.Algebra.exists_algHom_forall_apply_ne_zero_of_finiteType_of_isAlgClosed
    {k : Type*} [Field k] [IsAlgClosed k]
    {B : Type*} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    {ι : Type*} [Finite ι] (g : ι → B) (hg : ∀ i, g i ≠ 0) :
    ∃ χ : B →ₐ[k] k, ∀ i, χ (g i) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let b : B := ∏ i, g i
  have hb : b ∉ (⊥ : Ideal B) :=
    fun h => (Finset.prod_ne_zero_iff.mpr (fun i _ => hg i)) (Ideal.mem_bot.mp h)
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hzero : (⊥ : Ideal B).jacobson = ⊥ :=
    (Ideal.radical_eq_jacobson (⊥ : Ideal B)).symm.trans Ideal.radical_bot_of_isReduced
  obtain ⟨m, ⟨_, hm⟩, hbm⟩ := Ideal.eq_jacobson_iff_notMem.mp hzero b hb
  have : m.IsMaximal := hm
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let e : (B ⧸ m) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  refine ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ k m), fun i hi => hbm ?_⟩
  have hi' : e (Ideal.Quotient.mk m (g i)) = 0 := hi
  have him : g i ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp
    (e.injective (hi'.trans (map_zero e).symm))
  exact m.prod_mem (Finset.mem_univ i) him

end Algebra_exists_algHom_forall_apply_ne_zero_of_finiteType_of_isAlgClosed
end AlgebraicCurves.Foundations.FieldTheory.Proofs
end ProofImplementation
