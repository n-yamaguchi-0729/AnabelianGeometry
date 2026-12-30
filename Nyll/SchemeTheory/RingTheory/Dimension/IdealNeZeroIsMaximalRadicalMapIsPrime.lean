/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.AlgebraMonicIrreducibleMapAlgebraicClosureHypersurfaceModel
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.Flat.GeometricallyIrreducibleFibreLocus
import StacksFrontier.RingTheory.GeometricallyIntegral.GoodIrreducible
import StacksFrontier.RingTheory.GeometricallyIrreducible.Criteria
import StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.SeparableTensor

/-! # Irreducible closed fibers near a geometrically irreducible generic fiber -/

public section

open scoped TensorProduct
open Stacks.Irreducibility.SeparableCriteria
open AlgebraicCurves.Foundations.FieldTheory.Proofs.SeparableHypersurfaceModel.P2mHypModel

universe u v w

private theorem genericEmbedding {R T : Type v} [CommRing R] [IsDomain R] [CommRing T]
    [Algebra R T] {L : Type w} [Field L] [Algebra R L]
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    (f : T →ₐ[R] L) (hf : Function.Injective f) :
    Function.Injective (AlgHom.liftEquiv R (FractionRing R) T L f) := by
  let K : Type v := FractionRing R
  let : Algebra T (K ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid T (nonZeroDivisors R)
  let : IsLocalization M (K ⊗[R] T) := IsLocalization.tensorRight K (nonZeroDivisors R)
  let g : K ⊗[R] T →ₐ[K] L := AlgHom.liftEquiv R K T L f
  apply IsLocalization.injective_of_map_algebraMap_zero (M := M) (K ⊗[R] T) g.toRingHom
  intro x hx
  change (AlgHom.liftEquiv R K T L f) (1 ⊗ₜ[R] x) = 0 at hx
  rw [AlgHom.liftEquiv_tmul, one_smul] at hx
  rw [hf (hx.trans (map_zero f).symm), map_zero]

/-- It suffices to check irreducibility after tensoring with the separable closure.
The tensor of the ambient field is a domain by relative separable closedness. -/
private theorem geometricGeneric {K A : Type v} [Field K] [CommRing A] [Algebra K A]
    {L : Type w} [Field L] [Algebra K L] (j : A →ₐ[K] L) (hj : Function.Injective j)
    (h : separableClosure K L = ⊥) :
    ∀ (E : Type v) [Field E] [Algebra K E], IrreducibleSpace (PrimeSpectrum (A ⊗[K] E)) := by
  apply ((AlgebraicGeometry.geometricallyIrreducible_tfae K A (SeparableClosure K)
    (AlgebraicClosure K)).out 3 1).mp
  let S : Type v := SeparableClosure K
  let : IsDomain (L ⊗[K] S) := geomIrred_tensor_sep_isDomain K L h
  let swap := (Algebra.TensorProduct.comm K S L).toRingEquiv
  let : IsDomain (S ⊗[K] L) := Function.Injective.isDomain swap.toRingHom swap.injective
  let map := Algebra.TensorProduct.map (AlgHom.id K S) j
  let : IsDomain (S ⊗[K] A) := Function.Injective.isDomain map.toRingHom
    (injective_tensorProduct_map_id (R := S) j hj)
  let flip := (Algebra.TensorProduct.comm K A S).toRingEquiv
  let : IsDomain (A ⊗[K] S) := Function.Injective.isDomain flip.toRingHom flip.injective
  exact inferInstanceAs (IrreducibleSpace (PrimeSpectrum (A ⊗[K] S)))

private theorem genericInLocus {R T : Type v} [CommRing R] [IsDomain R] [CommRing T]
    [Algebra R T] {L : Type w} [Field L] [Algebra R L]
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    (f : T →ₐ[R] L) (hf : Function.Injective f) (h : separableClosure (FractionRing R) L = ⊥) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ Algebra.geometricallyIrreducibleFibreLocus R
      T := by
  by_contra outside
  obtain ⟨E, _, _, ker, bad⟩ :=
    (Algebra.not_mem_geometricallyIrreducibleFibreLocus_iff _).mp outside
  let : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr
    ((RingHom.injective_iff_ker_eq_bot _).mpr ker)
  let K : Type v := FractionRing R
  let : Algebra K E := FractionRing.liftAlgebra R E
  let : IsScalarTower R K E := FractionRing.isScalarTower_liftAlgebra R E
  have good := geometricGeneric (AlgHom.liftEquiv R K T L f) (genericEmbedding f hf) h E
  let e := ((Algebra.TensorProduct.comm R T E).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R K E E T).symm.toRingEquiv).trans
      (Algebra.TensorProduct.comm K E (K ⊗[R] T)).toRingEquiv
  exact bad (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
    (isPrime_nilradical_of_injective e.toRingHom e.injective
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp good)))

private theorem closedFiber {R T : Type v} [CommRing R] [CommRing T] [Algebra R T]
    {C : Type w} [CommRing C] [Algebra R C] (e : T ≃ₐ[R] C)
    (n : Ideal R) [n.IsMaximal]
    (good : (⟨n, inferInstance⟩ : PrimeSpectrum R) ∈
      Algebra.geometricallyIrreducibleFibreLocus R T) :
    (n.map (algebraMap R C)).radical.IsPrime := by
  let : Field (R ⧸ n) := Ideal.Quotient.field n
  have irr : IrreducibleSpace (PrimeSpectrum (T ⊗[R] (R ⧸ n))) := by
    by_contra bad
    exact (Algebra.not_mem_geometricallyIrreducibleFibreLocus_iff
      (⟨n, inferInstance⟩ : PrimeSpectrum R)).mpr
        ⟨R ⧸ n, inferInstance, inferInstance, Ideal.mk_ker, bad⟩ good
  let I : Ideal C := n.map (algebraMap R C)
  let q := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C n).toRingEquiv.trans
    (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : (R ⧸ n) ≃ₐ[R] (R ⧸ n))).toRingEquiv
  have prime : (nilradical (C ⧸ I)).IsPrime :=
    isPrime_nilradical_of_injective q.toRingHom q.injective
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp irr)
  have contract := prime.comap (Ideal.Quotient.mk I)
  rw [nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker] at contract
  exact contract

/-- The relative separable closedness of the base function field gives an open
neighborhood of its generic point with irreducible closed fibers. -/
theorem Ideal.exists_ne_zero_and_forall_isMaximal_radical_map_isPrime
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∀ n : Ideal R, n.IsMaximal → r ∉ n →
      n.map (algebraMap R C) = ⊤ ∨ (n.map (algebraMap R C)).radical.IsPrime := by
  let K : Type v := FractionRing R
  let L : Type w := FractionRing C
  let : Algebra K L := FractionRing.liftAlgebra R L
  let : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  let : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k C L, IsScalarTower.algebraMap_apply k R C,
      IsScalarTower.algebraMap_apply R C L]
  have constants : separableClosure K L = ⊥ := by
    refine bot_unique fun x hx => IntermediateField.mem_bot.mpr ?_
    exact forall_isSeparable_mem_range (k := k) (R := R) (K := K) (L := L) hgi x
      (mem_separableClosure_iff.mp hx)
  -- A finite presentation by generators puts the two rings in the universe of R.
  obtain ⟨d, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R C)
  let T : Type v := MvPolynomial (Fin d) R ⧸ RingHom.ker g.toRingHom
  let e : T ≃ₐ[R] C := Ideal.quotientKerAlgEquivOfSurjective (f := g) hg
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let f : T →ₐ[R] L := (IsScalarTower.toAlgHom R C L).comp e.toAlgHom
  have hf : Function.Injective f := (IsFractionRing.injective C L).comp e.injective
  have spread :=
    Algebra.exists_basicOpen_subset_geometricallyIrreducibleFibreLocus_iff_isConstructible.{v}.mpr
    Algebra.isConstructible_geometricallyIrreducibleFibreLocus_of_finiteType
  obtain ⟨r, hr, good⟩ := spread R T (genericInLocus f hf constants)
  refine ⟨r, hr, fun n hn avoid => Or.inr ?_⟩
  exact closedFiber e n (good (show (⟨n, hn.isPrime⟩ : PrimeSpectrum R) ∈
    PrimeSpectrum.basicOpen r from avoid))
