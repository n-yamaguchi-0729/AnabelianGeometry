/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.NormalDomainRoot
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootDivisorGaloisNormalization
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothRootNormalization
public import Nyll.EtaleFundamentalGroups.Kummer.GenericTensor.IntegralClosure.LocalizedComponent
public import Nyll.EtaleFundamentalGroups.Kummer.GenericTensor.IntegralClosure.Product
public import Nyll.EtaleFundamentalGroups.Kummer.NormalCrossings.Galois.FullRootCover.FixedComponentEtale
public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.Basic
public import Nyll.EtaleFundamentalGroups.Purity.SpecialLocal.RegularBoundaryPurity
public import Nyll.SchemeTheory.RingTheory.Descent.EtalePrimeLocalization
public import Nyll.SchemeTheory.RingTheory.Localization.Fraction.PrimeFractionRing
public import StacksFrontier.RingTheory.Smooth.RegularRing
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Prime-to-p extension on a smooth affine chart

Let `R` be a smooth domain over a DVR `B`, with prime special-fibre
parameter `t` and positive residue characteristic `p`. A finite Galois
function-field extension of degree prime to `p`, whose normalization is
étale after inverting `t`, extends to a finite étale cover after adjoining
the degree-th root of `t` on the actual chart.

The root chart is the original base change from the root DVR over `B`.
Its regularity, its domain property, the fraction fields, and all local
normalization comparisons are constructed. The tame calculation at the
root divisor and the original cover away from that divisor supply the
height-one étaleness used by purity. The whole generic tensor product,
including all its components, is recovered as the generic fibre.

This is the affine prime-special-fibre extension step in Stacks Project,
Proposition 58.30.3: https://stacks.math.columbia.edu/tag/0C0R. Gluing these
extensions and passing to arbitrary geometric generic covers of a smooth
proper scheme remain separate steps.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- On a regular chart, a prime parameter with tame residue data gives a
finite étale normalization after taking the degree-th root, provided the
root chart is regular. The generic tensor product keeps all components. -/
theorem finiteEtale_primeParameterGaloisDegree_normalization
    (R L : Type u) [CommRing R] [IsDomain R] [IsRegularRing R]
    (p : R) (hp : Prime p) :
    let P := Ideal.span ({p} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    let V := Localization.AtPrime P
    let K := FractionRing V
    ∀ [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L] [IsGalois K L],
      (CharZero (V ⧸ IsLocalRing.maximalIdeal V) ∨
        ∃ c : ℕ, c.Prime ∧ CharP (V ⧸ IsLocalRing.maximalIdeal V) c ∧
          Nat.Coprime (Module.finrank K L) c) →
      (Localization.awayMap (algebraMap R (integralClosure R L)) p).Etale →
      let n := Module.finrank K L
      let hn : 0 < n := Module.finrank_pos
      let D := AdjoinRoot (Polynomial.X ^ n - C p)
      IsRegularRing D →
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
      FiniteEtaleNormalization D F G := by
  intro P hP V K hFieldL aKL aRL hRKL hFiniteL hGaloisL htame hAway
    n hn D hRegularD q hq hqP W aVW hDomainW hDvrW Rn eLocal hFreeRn hFreeW F aKF G aDG
  exact finiteEtale_primeParameter_normalization_of_root_etale R L p hp hAway n hn hRegularD
    (finiteEtale_rootDivisorGaloisDegree_normalization_of_tame_residue R p hp L htame).2

/-- On a smooth domain with prime special fibre, adjoining the degree-th
root of the base uniformizer makes a prime-to-p Galois generic cover finite
étale by its actual normalization. No ramification, normalization, or
root-chart comparison is an input. -/
theorem finiteEtale_smoothPrimeFiberGaloisDegree_normalization
    (B R L : Type u)
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (c : ℕ) (hc : c.Prime) [CharP (IsLocalRing.ResidueField B) c]
    [CommRing R] [IsDomain R] [Algebra B R] [Algebra.Smooth B R]
    (π : B) (hπ : Prime π) (hp : Prime (algebraMap B R π)) :
    let p := algebraMap B R π
    let P := Ideal.span ({p} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    let V := Localization.AtPrime P
    let K := FractionRing V
    ∀ [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L] [IsGalois K L],
      Nat.Coprime (Module.finrank K L) c →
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
      let : IsRegularRing R := Algebra.isRegularRing_of_smooth B R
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
      FiniteEtaleNormalization D F G := by
  intro p P hP V K hFieldL aKL aRL hRKL hFiniteL hGaloisL hdegree hAway
    n hn D q hq hqP W aVW hRegularR hDomainW hDvrW Rn eLocal hFreeRn hFreeW F aKF G aDG
  have hRegD : IsRegularRing D := by
    let Bn := AdjoinRoot (Polynomial.X ^ n - C π)
    let : Algebra Bn D := rootBaseChangeRootAlgebra B R n π
    exact (uniformizerRoot_smoothBaseChange_regular B R n hn π hπ).2.1
  have : IsLocalHom (algebraMap B V) := by
    apply isLocalHom_of_uniformizer_mem_maximalIdeal hπ
    change algebraMap R V p ∈ IsLocalRing.maximalIdeal V
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V P p).mpr
      (Ideal.mem_span_singleton_self p)
  have hCharP : CharP (V ⧸ IsLocalRing.maximalIdeal V) c := by
    let fbar := IsLocalRing.ResidueField.map (algebraMap B V)
    exact (fbar.charP_iff fbar.injective c).mp inferInstance
  exact finiteEtale_primeParameterGaloisDegree_normalization R L p hp
    (Or.inr ⟨c, hc, hCharP, hdegree⟩) hAway hRegD

end EtaleFundamentalGroups.Kummer
