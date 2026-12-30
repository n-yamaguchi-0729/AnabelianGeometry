/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RelativeCurveChart
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothGaloisRootNormalization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Smooth.Flat
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.KummerAlgebra

/-! # Removing ramification at a marked section on a relative curve -/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- In an étale chart whose affine coordinate cuts out a section over a
domain, that coordinate is a prime parameter. -/
theorem prime_etale_coordinate_of_section_kernel
    (B A : Type u) [CommRing B] [IsDomain B] [CommRing A] [Nontrivial A]
    [Algebra B[X] A] [Algebra.Etale B[X] A] (s : A →+* B)
    (hs : RingHom.ker s = Ideal.span {algebraMap B[X] A X}) :
    Prime (algebraMap B[X] A X) := by
  have hRegular : IsSMulRegular A (X : B[X]) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) (r := (X : B[X]))
      (mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero)
  have hne : algebraMap B[X] A X ≠ 0 := by
    intro hzero
    exact one_ne_zero (hRegular (show X • (1 : A) = X • 0 by
        simp only [Algebra.smul_def, hzero, mul_one, mul_zero]))
  exact (Ideal.span_singleton_prime hne).mp (hs ▸ RingHom.ker_isPrime s)

/-- On an étale chart carrying a section over a regular base of
characteristic zero, taking the degree-th root of the coordinate gives a
smooth chart with its root divisor isomorphic to the original base.
A Galois cover étale away from that section has finite étale normalization
on the root chart with the original generic tensor product. -/
theorem finiteEtale_sectionCoordinateGaloisDegree_normalization
    (B R L : Type u) [CommRing B] [IsDomain B] [CharZero B] [IsRegularRing B]
    [CommRing R] [IsDomain R] [Algebra B R] [Algebra B[X] R]
    [IsScalarTower B B[X] R] [Algebra.Etale B[X] R] (s : R →ₐ[B] B)
    (hs : RingHom.ker s.toRingHom = Ideal.span {algebraMap B[X] R X}) :
    let : IsRegularRing R := by
      let : Algebra.Smooth B B[X] :=
        Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B (Fin 1))
      let : Algebra.Smooth B R := Algebra.Smooth.comp B B[X] R
      exact Algebra.isRegularRing_of_smooth B R
    let p := algebraMap B[X] R X
    let hp := prime_etale_coordinate_of_section_kernel B R s.toRingHom hs
    let P := Ideal.span ({p} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    let V := Localization.AtPrime P
    let K := FractionRing V
    ∀ [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L] [IsGalois K L],
      (Localization.awayMap (algebraMap R (integralClosure R L)) p).Etale →
      let n := Module.finrank K L
      let hn : 0 < n := Module.finrank_pos
      let D := AdjoinRoot (Polynomial.X ^ n - C p)
      let q := Ideal.span ({AdjoinRoot.root (Polynomial.X ^ n - C p)} : Set D)
      let : q.IsPrime := Ideal.isPrime_span_singleton_of_prime
        (prime_adjoinRoot_root_of_prime hn hp)
      let : q.LiesOver P := span_root_liesOver_span_radicand hn hp
      let W := Localization.AtPrime q
      let : Algebra V W := Localization.AtPrime.algebraOfLiesOver P q
      let : IsDomain W :=
        (adjoinRootLocalizationAtRootPrime_dvr hn hp).choose
      let : IsDiscreteValuationRing W :=
        (adjoinRootLocalizationAtRootPrime_dvr hn hp).choose_spec
      let Rn := AdjoinRoot (Polynomial.X ^ n - C (algebraMap R V p))
      let eLocal : Rn ≃ₐ[V] W :=
        adjoinRootLocalizationAtRootPrimeAlgEquiv hn hp
      let : Module.Free V Rn :=
        @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ (algebraMap R V p) _ ⟨hn.ne'⟩
      let : Module.Free V W := Module.Free.of_equiv eLocal.toLinearEquiv
      let F := FractionRing W
      let : Algebra K F := FractionRing.liftAlgebra V F
      let G := F ⊗[K] L
      let : Algebra D G := genericTensorProductLeftScalarAlgebra
      Algebra.Smooth B D ∧
        Nonempty ((D ⧸ Ideal.span {AdjoinRoot.root (Polynomial.X ^ n - C p)}) ≃ₐ[B] B) ∧
        FiniteEtaleNormalization D F G := by
  intro hRegR p hp P hP V K hFieldL aKL aRL hRKL hFiniteL hGaloisL hAway
    n hn D q hq hqP W aVW hDomainW hDvrW Rn eLocal hFreeRn hFreeW F aKF G aDG
  have hsurj : Function.Surjective s := fun b ↦ ⟨algebraMap B R b, s.commutes b⟩
  let e : (R ⧸ P) ≃+* B := (Ideal.quotEquivOfEq hs.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)
  have : CharZero (R ⧸ P) :=
    charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  have hCharZero : CharZero (V ⧸ IsLocalRing.maximalIdeal V) := by
    change CharZero P.ResidueField
    let i : (R ⧸ P) →+* P.ResidueField := algebraMap _ _
    have hi : Function.Injective i := Ideal.injective_algebraMap_quotient_residueField P
    exact charZero_of_injective_ringHom (f := i) hi
  have hSmooth : Algebra.Smooth B D := smooth_adjoinRoot_of_etale_coordinate B R n
  let : Algebra.Smooth B D := hSmooth
  have hReg : IsRegularRing D := Algebra.isRegularRing_of_smooth B D
  let eRoot : (D ⧸ q) ≃ₐ[B] B := by
    let : NeZero n := ⟨hn.ne'⟩
    refine AlgEquiv.ofCommutes ((AlgebraicGeometry.Abhyankar.quotRootEquiv R p n).trans e) ?_
    intro b
    exact (congrArg e (AlgebraicGeometry.Abhyankar.toQuot_algebraMap R p n
      (algebraMap B R b))).trans (s.commutes b)
  exact ⟨hSmooth, ⟨eRoot⟩,
    finiteEtale_primeParameterGaloisDegree_normalization R L p hp (.inl hCharZero) hAway hReg⟩

end EtaleFundamentalGroups.Kummer
