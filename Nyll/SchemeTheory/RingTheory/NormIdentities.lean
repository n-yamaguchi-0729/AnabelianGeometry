/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.SchemeTheory.RingTheory.GenericFiber.Finite
import Mathlib.RingTheory.NormTrace
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Tactic.Choose
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.Ring.RingNF
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import StacksCore.RingTheory.NormTrace
import StacksFrontier.RingTheory.Norm.BaseChangeProduct

/-!
# Norm identities for finite algebras

We evaluate characteristic polynomials for the scalar and nilpotent formulas,
differentiate the norm over dual numbers, and transport norms along the generic
pushout and the two-field decomposition of a tensor product.
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra

open Polynomial

universe u v w w'

theorem norm_of_subsingleton {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Subsingleton A] (a : A) : Algebra.norm R a = 1 := by
  rw [Subsingleton.elim a 1, map_one]

/-- A scalar translate of the norm is the characteristic polynomial of multiplication. -/
theorem norm_scalar_sub_eval_charpoly
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    (x : A) (c : R) :
    norm R (algebraMap R A c - x) = ((lmul R A x).charpoly).eval c := by
  rw [norm_apply, map_sub, AlgHom.commutes, LinearMap.eval_charpoly]

theorem norm_algebraMap_sub_eq_eval_minpoly_pow
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) (c : K) :
    Algebra.norm K (algebraMap K L c - x)
      = ((minpoly K x).eval c) ^ (Module.finrank K L / (minpoly K x).natDegree) := by
  have integral : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let E := IntermediateField.adjoin K ({x} : Set L)
  have identify : E.toSubalgebra = Algebra.adjoin K ({x} : Set L) :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic integral.isAlgebraic
  have : Module.Free (Algebra.adjoin K ({x} : Set L)) L := by
    rw [← identify]
    exact inferInstanceAs (Module.Free E L)
  rw [norm_scalar_sub_eval_charpoly]
  change (LinearMap.mul K L x).charpoly.eval c = _
  rw [charPoly_mul_eq_minpoly_pow, eval_pow, ← identify]
  have degree : (minpoly K x).natDegree = Module.finrank K E :=
    (IntermediateField.adjoin.finrank integral).symm
  change (minpoly K x).eval c ^ Module.finrank E L = _
  rw [degree, ← Module.finrank_mul_finrank K E L, Nat.mul_div_cancel_left _ Module.finrank_pos]

theorem norm_algebraMap_sub_eq_minpoly_eval {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] [Module.Finite F F'] (x : F')
    (hdeg : (minpoly F x).natDegree = Module.finrank F F') (c : F) :
    Algebra.norm F (algebraMap F F' c - x) = (minpoly F x).eval c := by
  simpa only [hdeg, Nat.div_self Module.finrank_pos, pow_one] using
    norm_algebraMap_sub_eq_eval_minpoly_pow x c

theorem norm_eq_pow_finrank_of_isNilpotent_sub_algebraMap {R A : Type*} [CommRing R]
  [IsDomain R] [Ring A] [Algebra R A] [Module.Free R A] [Module.Finite R A] {a : A} {μ : R} (h :
  IsNilpotent (a - algebraMap R A μ)) : Algebra.norm R a = μ ^ Module.finrank R A := by
  have nil : IsNilpotent (algebraMap R A μ - a) := by
    rw [← neg_sub]
    exact h.neg
  have eq := norm_scalar_sub_eval_charpoly (algebraMap R A μ - a) μ
  rw [sub_sub_cancel, IsNilpotent.charpoly_eq_X_pow_finrank (nil.map (lmul R A)),
    eval_pow, eval_X] at eq
  exact eq

theorem norm_one_add_eps_tmul
    (A' B : Type u) [CommRing A'] [CommRing B] [Algebra A' B] [Module.Free A' B] [Module.Finite A'
      B] (f : B) :
    Algebra.norm (DualNumber A') ((1 : DualNumber A' ⊗[A'] B) + (DualNumber.eps : DualNumber A')
      ⊗ₜ[A'] f) =
      1 + TrivSqZeroExt.inr (Algebra.trace A' B f) := by
  classical
  let D := DualNumber A'
  let T := D ⊗[A'] B
  let x : T := (1 : D) ⊗ₜ[A'] f
  have traceX : trace D T x = algebraMap A' D (trace A' B f) := by
    unfold x
    rw [trace_apply, ← baseChange_lmul, LinearMap.trace_baseChange, ← trace_apply]
  have term : (DualNumber.eps : D) ⊗ₜ[A'] f = (DualNumber.eps : D) • x := by
    unfold x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  obtain ⟨r, hr⟩ := Algebra.norm_one_add_smul (DualNumber.eps : D) x
  rw [term, hr, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero, traceX,
    DualNumber.inr_eq_smul_eps]
  exact congrArg (1 + ·) (Algebra.smul_def (trace A' B f) (DualNumber.eps : D)).symm

theorem norm_one_tmul_eq_algebraMap_norm
    {K : Type u} [CommRing K] {L : Type v} [Ring L] [Algebra K L] [Module.Free K L] [Module.Finite
      K L]
    (K' : Type w) [CommRing K'] [Algebra K K'] (x : L) :
    Algebra.norm K' ((1 : K') ⊗ₜ[K] x : K' ⊗[K] L) = algebraMap K K' (Algebra.norm K x) := by
  calc
    _ = LinearMap.det ((lmul K L x).baseChange K') := by rw [baseChange_lmul, norm_apply]
    _ = _ := LinearMap.det_baseChange (lmul K L x)

theorem exists_monoidHom_algebraMap_eq_norm_of_isIntegrallyClosed
    {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B]
      [Algebra A B]
    [Algebra.IsIntegral A B]
    (K : Type w) (L : Type w') [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L] :
    ∃ N : B →* A, ∀ b : B, algebraMap A K (N b) = Algebra.norm K (algebraMap B L b) := by
  let i := (algebraMap A K).toMonoidHom
  let n := (norm K : L →* K).comp (algebraMap B L).toMonoidHom
  have values (x : B) : ∃ y, i y = n x := by
    have integral : IsIntegral A (algebraMap B L x) :=
      (Algebra.IsIntegral.isIntegral (R := A) x).algebraMap
    exact IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_norm K integral)
  choose g hg using values
  have inj : Function.Injective i := IsFractionRing.injective A K
  exact ⟨{ toFun := g
           map_one' := inj (by rw [hg, map_one, map_one])
           map_mul' := fun x y => inj (by rw [hg, map_mul, map_mul, hg, hg]) }, hg⟩

/-- The pushout itself supplies the tensor comparison used to transport norms. -/
theorem norm_pushout
    {K L D T : Type*} [CommRing K] [CommRing L] [CommRing D] [CommRing T]
    [Algebra K L] [Module.Free K L] [Module.Finite K L] [Algebra K D]
    [Algebra K T] [Algebra L T] [Algebra D T] [IsScalarTower K L T]
    [IsScalarTower K D T] [IsPushout K D L T] (x : L) :
    algebraMap K D (norm K x) = norm D (algebraMap L T x) := by
  rw [← Stacks.Norm.norm_tmul_one (A := D) x, ← norm_eq_of_algEquiv (IsPushout.equiv K D L T),
    IsPushout.equiv_tmul, map_one, one_mul]

theorem norm_algebraMap_eq_of_isPushout_of_isFractionRing
    {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [IsDomain A] [IsDomain B] [IsDomain A'] [IsDomain B']
    [Algebra A B] [Algebra A A'] [Algebra B B'] [Algebra A' B'] [Algebra A B']
    [IsScalarTower A B B'] [IsScalarTower A A' B'] [Algebra.IsPushout A B A' B']
    [Module.Finite A B] (hAB : Function.Injective (algebraMap A B)) (hA'B' : Function.Injective
      (algebraMap A' B'))
    (K L K' L' : Type u) [Field K] [Field L] [Field K'] [Field L']
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra A' K'] [IsFractionRing A' K'] [Algebra B' L'] [IsFractionRing B' L']
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [Algebra K' L'] [Algebra A' L'] [IsScalarTower A' K' L'] [IsScalarTower A' B' L']
    (φ : K →+* K') (hφ : φ.comp (algebraMap A K) = (algebraMap A' K').comp (algebraMap A A'))
    (b : B) :
    φ (Algebra.norm K (algebraMap B L b)) = Algebra.norm K' (algebraMap B' L' (algebraMap B B' b))
      := by
  let : Algebra K K' := φ.toAlgebra
  let : Algebra A K' := Algebra.compHom K' (algebraMap A A')
  let : Algebra B L' := Algebra.compHom L' (algebraMap B B')
  let : Algebra A L' := Algebra.compHom L' (algebraMap A A')
  let : Algebra K L' := Algebra.compHom L' φ
  have : IsScalarTower A A' K' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B B' L' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A A' L' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A K K' := IsScalarTower.of_algebraMap_eq' hφ.symm
  have : IsScalarTower A K' L' := IsScalarTower.to₁₃₄ A A' K' L'
  have : IsScalarTower A K L' := IsScalarTower.to₁₂₄ A K K' L'
  have : IsScalarTower A B' L' := IsScalarTower.to₁₃₄ A A' B' L'
  have : IsScalarTower A B L' := IsScalarTower.to₁₂₄ A B B' L'
  have : IsPushout A A' B B' := IsPushout.symm inferInstance
  have : Module.Finite A' B' := Module.Finite.equiv (IsPushout.equiv A A' B B').toLinearEquiv
  have : IsLocalization (algebraMapSubmonoid B (nonZeroDivisors A)) L :=
    EtaleFundamentalGroups.fractionField_isLocalization_of_algebraic A B L hAB
  have : IsLocalization (algebraMapSubmonoid B' (nonZeroDivisors A')) L' :=
    EtaleFundamentalGroups.fractionField_isLocalization_of_algebraic A' B' L' hA'B'
  have : Module.Finite K L := Module.Finite.of_isLocalization A B (nonZeroDivisors A)
  have : IsPushout A K B L :=
    (isPushout_of_isLocalization (nonZeroDivisors A) K B L).symm
  have outer : IsPushout A K' B L' := (IsPushout.comp_iff A A' B B').mpr
    (isPushout_of_isLocalization (nonZeroDivisors A') K' B' L').symm
  let map : K ⊗[A] B →ₐ[K] L' := TensorProduct.lift (ofId K L') (IsScalarTower.toAlgHom A B L')
    (fun _ _ => Commute.all _ _)
  let j := map.comp (IsPushout.equiv A K B L).symm.toAlgHom
  let : Algebra L L' := j.toRingHom.toAlgebra
  have : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun k => (j.commutes k).symm
  have : IsScalarTower B L L' := IsScalarTower.of_algebraMap_eq fun x => by
    have hx : IsPushout.equiv A K B L (1 ⊗ₜ[A] x) = algebraMap B L x := by
      rw [IsPushout.equiv_tmul, map_one, one_mul]
    change algebraMap B L' x = map ((IsPushout.equiv A K B L).symm (algebraMap B L x))
    rw [← hx, AlgEquiv.symm_apply_apply]
    unfold map
    rw [TensorProduct.lift_tmul, map_one, one_mul, IsScalarTower.toAlgHom_apply]
  have : IsScalarTower A L L' := IsScalarTower.to₁₃₄ A K L L'
  have : IsPushout K K' L L' := (IsPushout.comp_iff A K B L).mp outer
  exact (norm_pushout (D := K') (T := L') (algebraMap B L b)).trans
    (congrArg (norm K') (IsScalarTower.algebraMap_apply B L L' b).symm)

end Algebra

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_norm_algebraMap_sub_eq_minpoly_eval.S09NR

alias norm_algebraMap_sub := Algebra.norm_algebraMap_sub_eq_minpoly_eval

end Algebra_norm_algebraMap_sub_eq_minpoly_eval.S09NR

namespace Algebra_algebraMap_norm_eq_norm_mul_norm_of_adjoin_eq_top

namespace NormSplit

theorem surjective_of_adjoin_eq_top
    {F F₁ F₂ E : Type*} [Field F] [Field F₁] [Field F₂] [Field E]
    [Algebra F F₁] [Algebra F F₂] [Algebra F E] [Algebra F₁ E] [Algebra F₂ E]
    [IsScalarTower F F₁ E] [IsScalarTower F F₂ E]
    (μ : F₂ ⊗[F] F₁ →ₐ[F₂] E)
    (hμ : ∀ (a : F₂) (b : F₁), μ (a ⊗ₜ b) = algebraMap F₂ E a * algebraMap F₁ E b)
    (hgen : Algebra.adjoin F (Set.range (algebraMap F₁ E) ∪ Set.range (algebraMap F₂ E)) = ⊤) :
    Function.Surjective μ := by
  apply (AlgHom.range_eq_top (μ.restrictScalars F)).mp
  apply top_unique
  rw [← hgen]
  apply Algebra.adjoin_le
  rintro _ (⟨b, rfl⟩ | ⟨a, rfl⟩)
  · exact ⟨1 ⊗ₜ b, (hμ 1 b).trans (by rw [map_one, one_mul])⟩
  · exact ⟨a ⊗ₜ 1, (hμ a 1).trans (by rw [map_one, mul_one])⟩

/-- A single separating element makes the two surjections jointly surjective. -/
theorem prod_surjective {K T L M : Type*} [Field K] [CommRing T] [Field L] [Field M]
    [Algebra K T] [Algebra K L] [Algebra K M]
    (p : T →ₐ[K] L) (q : T →ₐ[K] M) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (t : T) (ht : p t ≠ 0) (hz : q t = 0) :
    Function.Surjective (p.prod q) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha⟩ := hq y
  obtain ⟨b, hb⟩ := hp ((x - p a) / p t)
  refine ⟨b * t + a, Prod.ext ?_ ?_⟩
  · change p (b * t + a) = x
    rw [map_add, map_mul, hb, div_mul_cancel₀ _ ht, sub_add_cancel]
  · change q (b * t + a) = y
    rw [map_add, map_mul, hz, mul_zero, zero_add, ha]

end NormSplit

theorem _root_.Algebra.algebraMap_norm_eq_norm_mul_norm_of_adjoin_eq_top
    {F F₁ F₂ Z Z' : Type*} [Field F] [Field F₁] [Field F₂] [Field Z] [Field Z']
    [Algebra F F₁] [Algebra F F₂]
    [Algebra F Z] [Algebra F₁ Z] [Algebra F₂ Z] [IsScalarTower F F₁ Z] [IsScalarTower F F₂ Z]
    [Algebra F Z'] [Algebra F₁ Z'] [Algebra F₂ Z'] [IsScalarTower F F₁ Z'] [IsScalarTower F F₂ Z']
    [FiniteDimensional F F₁] [FiniteDimensional F F₂]
    [FiniteDimensional F₁ Z] [FiniteDimensional F₁ Z']
    (hgen : Algebra.adjoin F (Set.range (algebraMap F₁ Z) ∪ Set.range (algebraMap F₂ Z)) = ⊤)
    (hgen' : Algebra.adjoin F (Set.range (algebraMap F₁ Z') ∪ Set.range (algebraMap F₂ Z')) = ⊤)
    (hdeg : Module.finrank F₁ Z + Module.finrank F₁ Z' = Module.finrank F F₂)
    (hne : ∃ (a : F₂) (b : F₁), algebraMap F₂ Z' a = algebraMap F₁ Z' b ∧
      algebraMap F₂ Z a ≠ algebraMap F₁ Z b)
    (g : F₁) :
    algebraMap F F₂ (Algebra.norm F g)
      = Algebra.norm F₂ (algebraMap F₁ Z g) * Algebra.norm F₂ (algebraMap F₁ Z' g) := by
  have : FiniteDimensional F Z := Module.Finite.trans F₁ Z
  have : FiniteDimensional F Z' := Module.Finite.trans F₁ Z'
  have : FiniteDimensional F₂ Z := Module.Finite.of_restrictScalars_finite F F₂ Z
  have : FiniteDimensional F₂ Z' := Module.Finite.of_restrictScalars_finite F F₂ Z'
  let T := F₂ ⊗[F] F₁
  let p : T →ₐ[F₂] Z := Algebra.TensorProduct.lift (Algebra.ofId F₂ Z)
    (IsScalarTower.toAlgHom F F₁ Z) (fun _ _ => Commute.all _ _)
  let q : T →ₐ[F₂] Z' := Algebra.TensorProduct.lift (Algebra.ofId F₂ Z')
    (IsScalarTower.toAlgHom F F₁ Z') (fun _ _ => Commute.all _ _)
  have hp (a : F₂) (b : F₁) : p (a ⊗ₜ[F] b) = algebraMap F₂ Z a * algebraMap F₁ Z b :=
    Algebra.TensorProduct.lift_tmul _ _ _ a b
  have hq (a : F₂) (b : F₁) : q (a ⊗ₜ[F] b) = algebraMap F₂ Z' a * algebraMap F₁ Z' b :=
    Algebra.TensorProduct.lift_tmul _ _ _ a b
  obtain ⟨a, b, same, distinct⟩ := hne
  have onto : Function.Surjective (p.prod q) := by
    refine NormSplit.prod_surjective p q (NormSplit.surjective_of_adjoin_eq_top p hp hgen)
      (NormSplit.surjective_of_adjoin_eq_top q hq hgen')
      (a ⊗ₜ[F] (1 : F₁) - (1 : F₂) ⊗ₜ[F] b) ?_ ?_
    · rw [map_sub, hp, hp, map_one, map_one, one_mul, mul_one]
      exact sub_ne_zero.mpr distinct
    · rw [map_sub, hq, hq, map_one, map_one, one_mul, mul_one, same, sub_self]
  have dim : Module.finrank F₂ T = Module.finrank F₂ (Z × Z') := by
    unfold T
    rw [Module.finrank_baseChange]
    have positive : 0 < Module.finrank F F₂ := Module.finrank_pos
    apply Nat.eq_of_mul_eq_mul_left positive
    rw [Module.finrank_prod, mul_add, Module.finrank_mul_finrank F F₂ Z,
      Module.finrank_mul_finrank F F₂ Z', ← Module.finrank_mul_finrank F F₁ Z,
      ← Module.finrank_mul_finrank F F₁ Z', ← mul_add, hdeg, mul_comm]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
    (f := (p.prod q).toLinearMap)).mpr onto
  let split := AlgEquiv.ofBijective (p.prod q) ⟨inj, onto⟩
  have eval : split ((1 : F₂) ⊗ₜ[F] g) = (algebraMap F₁ Z g, algebraMap F₁ Z' g) :=
    Prod.ext ((hp 1 g).trans (by rw [map_one, one_mul])) ((hq 1 g).trans (by rw [map_one, one_mul]))
  rw [← Stacks.Norm.norm_tmul_one (A := F₂) g, ← Algebra.norm_eq_of_algEquiv split, eval,
    Stacks.Norm.norm_prod_apply]

end Algebra_algebraMap_norm_eq_norm_mul_norm_of_adjoin_eq_top

end AlgebraicCurves.Foundations.Algebra.Proofs
