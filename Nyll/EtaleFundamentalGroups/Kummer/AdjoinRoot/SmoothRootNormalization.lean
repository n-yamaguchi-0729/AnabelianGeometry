/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.NormalDomainRoot
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootDivisorNormalization
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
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
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import StacksFrontier.RingTheory.Nagata.PthRoot

/-!
# Extending a generic cover on a smooth affine chart

Let `R` be a smooth domain over a DVR `B`, with prime special-fibre
parameter `p`. In residue characteristic zero, the normalization of `R`
in a finite separable function-field extension, étale after inverting
`p`, becomes finite étale after adjoining the factorial-degree root of
`p` on the actual chart.

The root chart is the original base change from the corresponding root
DVR over `B`. Its regularity, its domain property, the fraction fields,
and all local normalization comparisons are constructed. Primes away
from the root divisor are handled by the original étale cover. A
height-one prime containing the root is the root prime itself, where the
DVR normalization calculation applies. Purity supplies global étaleness
of each literal generic tensor component; the actual product comparison
then reconstructs the whole cover.

This is the affine prime-special-fibre extension step in Stacks Project,
Proposition 58.30.2: https://stacks.math.columbia.edu/tag/0C0Q.
Passing from these charts to an arbitrary smooth proper scheme and its
geometric generic covers is a separate step.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The normalization in G is finite étale over D and recovers G after base change to F. -/
abbrev FiniteEtaleNormalization (D F G : Type u) [CommRing D] [CommRing F] [CommRing G]
    [Algebra D F] [Algebra D G] [Algebra F G] : Prop :=
  Module.Finite D (integralClosure D G) ∧ Algebra.Etale D (integralClosure D G) ∧
    Nonempty (F ⊗[D] integralClosure D G ≃ₐ[F] G)

/-- On a regular root chart, étaleness off the parameter and at the root divisor
suffices for finite étaleness of the normalization in the full tensor product.
This purity step applies to every positive exponent and finite separable extension. -/
theorem finiteEtale_primeParameter_normalization_of_root_etale
    (R L : Type u) [CommRing R] [IsDomain R] [IsRegularRing R]
    (p : R) (hp : Prime p) :
    let P := Ideal.span ({p} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    let V := Localization.AtPrime P
    let K := FractionRing V
    ∀ [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L] [Algebra.IsSeparable K L],
      (Localization.awayMap (algebraMap R (integralClosure R L)) p).Etale →
      ∀ (n : ℕ) (hn : 0 < n),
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
      (let : Algebra W G := genericTensorProductLeftScalarAlgebra
       Algebra.Etale W (integralClosure W G)) →
      FiniteEtaleNormalization D F G := by
  intro P hP V K hFieldL aKL aRL hRKL hFiniteL hSepL hAway
    n hn D hRegularD q hq hqP W aVW hDomainW hDvrW Rn eLocal hFreeRn hFreeW F aKF G aDG hRootLocal
  let : Algebra V K := OreLocalization.instAlgebra
  let : Algebra W F := OreLocalization.instAlgebra
  have : IsFractionRing R K := SchemeTheory.isFractionRing_of_localizationAtPrime P
  have : IsIntegrallyClosed R := IsRegularRing.isIntegrallyClosed R
  have : IsDomain D :=
    isDomain_adjoinRoot_X_pow_sub_C_of_prime hn _ hp
  have : IsIntegrallyClosed D := IsRegularRing.isIntegrallyClosed D
  have : IsFractionRing D F := SchemeTheory.isFractionRing_of_localizationAtPrime q
  have : IsScalarTower V K F := FractionRing.isScalarTower_liftAlgebra V F
  have : IsScalarTower R V F := IsScalarTower.to₁₂₄ R V W F
  have : IsScalarTower R K F := IsScalarTower.to₁₃₄ R V K F
  let C₀ := integralClosure R L
  have : Module.Finite R C₀ := IsIntegralClosure.finite R K L C₀
  have : IsFractionRing C₀ L :=
    IsIntegralClosure.isFractionRing_of_finite_extension R K L C₀
  have : FaithfulSMul R C₀ := FaithfulSMul.of_field_isFractionRing R C₀ K L
  have hEtale : Algebra.Etale D (integralClosure D G) := by
    apply integralClosure_genericTensorProduct_etale
    intro m hm
    let M := GenericTensorFieldComponent m
    let : Algebra D M := genericTensorFieldComponentLeftScalarAlgebra m
    have : IsScalarTower D F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hLocalAway (s : Ideal D) [s.IsPrime]
        (hsp : algebraMap R D p ∉ s) :
        Algebra.Etale (Localization.AtPrime s)
          (Localization (Algebra.algebraMapSubmonoid (integralClosure D M) s.primeCompl)) := by
      have hdisj : Disjoint ((Submonoid.powers (algebraMap R D p) : Submonoid D) : Set D)
          (s : Set D) := by
        rw [Set.disjoint_left]
        intro x hx hs
        obtain ⟨k, rfl⟩ := hx
        exact hsp ((inferInstance : s.IsPrime).mem_of_pow_mem k hs)
      exact localization_integralClosure_genericTensorFieldComponent_etale_of_awayMap
        (A := R) (C := C₀) (D := D) (F := K) (E := L) (K := F) p hp.ne_zero
        hAway s hdisj m
    have hLocalRoot : Algebra.Etale W
        (Localization (Algebra.algebraMapSubmonoid (integralClosure D M) q.primeCompl)) :=
      localization_integralClosure_genericTensorFieldComponent_etale_of_product
        D K F L q hRootLocal m
    let Z : Set (PrimeSpectrum D) := {s | algebraMap R D p ∈ s.asIdeal}
    apply SpecialLocalPurity.integralClosure_etale_of_regular_boundary (K := F) Z
    · intro s _
      exact inferInstance
    · intro Q hQ
      let s : PrimeSpectrum D := PrimeSpectrum.comap (algebraMap D (integralClosure D M)) Q
      exact SchemeTheory.isEtaleAt_of_localizedAlgebra_etale s
        (hLocalAway s.asIdeal hQ) Q rfl
    · intro s hs hsHeight Q hQ hQs
      let sPoint : PrimeSpectrum D := ⟨s, hs⟩
      let QPoint : PrimeSpectrum (integralClosure D M) := ⟨Q, hQ⟩
      have hUnder : PrimeSpectrum.comap (algebraMap D (integralClosure D M)) QPoint = sPoint :=
        PrimeSpectrum.ext (Q.over_def s).symm
      apply SchemeTheory.isEtaleAt_of_localizedAlgebra_etale sPoint _ QPoint hUnder
      by_cases hsp : algebraMap R D p ∈ s
      · have hRootMem : AdjoinRoot.root (Polynomial.X ^ n - C p) ∈ s := by
          apply (inferInstance : s.IsPrime).mem_of_pow_mem n
          rw [Stacks.Nagata.PthRootDescent.root_pow_eq (p := n) p]
          exact hsp
        have hsq : s = q := s.eq_span_singleton_of_height_eq_one hsHeight hRootMem
          (prime_adjoinRoot_root_of_prime hn hp)
        subst s
        exact hLocalRoot
      · exact hLocalAway s hsp
  exact finiteEtale_genericTensorProduct_of_etale D K F L hEtale

/-- Over a smooth affine domain with prime special fibre, the actual
factorial root base change makes a finite separable generic cover,
initially étale off the special fibre, finite étale everywhere by its
literal normalization. The entire generic tensor product is recovered. -/
theorem finiteEtale_smoothPrimeFiberFactorial_normalization
    (B R L : Type u)
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [CharZero (IsLocalRing.ResidueField B)]
    [CommRing R] [IsDomain R] [Algebra B R] [Algebra.Smooth B R]
    (π : B) (hπ : Prime π) (hp : Prime (algebraMap B R π)) :
    let p := algebraMap B R π
    let P := Ideal.span ({p} : Set R)
    let : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
    let V := Localization.AtPrime P
    let K := FractionRing V
    ∀ [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L] [Algebra.IsSeparable K L],
      (Localization.awayMap (algebraMap R (integralClosure R L)) p).Etale →
      let n := (Module.finrank K L).factorial
      let D := AdjoinRoot (Polynomial.X ^ n - C p)
      let q := Ideal.span ({AdjoinRoot.root (Polynomial.X ^ n - C p)} : Set D)
      let : q.IsPrime := Ideal.isPrime_span_singleton_of_prime
        (prime_adjoinRoot_root_of_prime (Nat.factorial_pos _) hp)
      let : q.LiesOver P := span_root_liesOver_span_radicand (Nat.factorial_pos _) hp
      let W := Localization.AtPrime q
      let : Algebra V W := Localization.AtPrime.algebraOfLiesOver P q
      let : IsRegularRing R := Algebra.isRegularRing_of_smooth B R
      let : IsDomain W :=
        (adjoinRootLocalizationAtRootPrime_dvr (Nat.factorial_pos _) hp).choose
      let : IsDiscreteValuationRing W :=
        (adjoinRootLocalizationAtRootPrime_dvr (Nat.factorial_pos _) hp).choose_spec
      let Rn := AdjoinRoot (Polynomial.X ^ n - C (algebraMap R V p))
      let eLocal : Rn ≃ₐ[V] W :=
        adjoinRootLocalizationAtRootPrimeAlgEquiv (Nat.factorial_pos _) hp
      let : Module.Free V Rn :=
        @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ (algebraMap R V p) n
          ⟨(Nat.factorial_pos _).ne'⟩
      let : Module.Free V W := Module.Free.of_equiv eLocal.toLinearEquiv
      let F := FractionRing W
      let : Algebra K F := FractionRing.liftAlgebra V F
      let G := F ⊗[K] L
      let : Algebra D G := genericTensorProductLeftScalarAlgebra
      FiniteEtaleNormalization D F G := by
  intro p P hP V K hFieldL aKL aRL hRKL hFiniteL hSepL hAway
    n D q hq hqP W aVW hRegularR hDomainW hDvrW Rn eLocal hFreeRn hFreeW F aKF G aDG
  have : IsRegularRing D := by
    let Bn := AdjoinRoot (Polynomial.X ^ n - C π)
    let : Algebra Bn D := rootBaseChangeRootAlgebra B R n π
    exact (uniformizerRoot_smoothBaseChange_regular B R n (Nat.factorial_pos _) π hπ).2.1
  have : IsLocalHom (algebraMap B V) := by
    apply isLocalHom_of_uniformizer_mem_maximalIdeal hπ
    change algebraMap R V p ∈ IsLocalRing.maximalIdeal V
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V P p).mpr
      (Ideal.mem_span_singleton_self p)
  have hCharZero : CharZero (V ⧸ IsLocalRing.maximalIdeal V) := by
    let fbar := IsLocalRing.ResidueField.map (algebraMap B V)
    exact charZero_of_injective_ringHom fbar.injective
  apply finiteEtale_primeParameter_normalization_of_root_etale R L p hp hAway n
    (Nat.factorial_pos _) (inferInstance : IsRegularRing D)
  let : Algebra V K := OreLocalization.instAlgebra
  let : Algebra V L := ((algebraMap K L).comp (algebraMap V K)).toAlgebra
  have : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq' rfl
  exact (finiteEtale_rootDivisorFactorial_normalization R p hp L hCharZero).2

end EtaleFundamentalGroups.Kummer
