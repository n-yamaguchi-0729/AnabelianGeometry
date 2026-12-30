/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.UniformizerRamification
public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Basic
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Residue
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.StandardExample

/-!
# Kummer covers at a reduced boundary

The positive root cover over `A_P` is an actual localization of the original
root algebra `A[X] / (X ^ n - f)`. Its closed prime is constructed by
pulling back the maximal ideal; no prime or local-ring comparison is assumed.

If `A` is Noetherian, `f` is a nonzerodivisor, and `A / (f)` is reduced,
then at every minimal prime over `(f)` this root algebra over `A_P` is a
DVR and is the integral closure of `A_P` in its fraction field. The
ramification index is `n`, and the canonical residue map is bijective.
When `n` is a unit in `A`, this index is a unit in the base residue field.

These are the local algebra and ramification calculations for the standard
cover in Stacks Project, Example 58.31.4 (tag `0EYF`):
https://stacks.math.columbia.edu/tag/0EYF
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open scoped TensorProduct

universe u

/-- Over a prime containing the radicand, the base-changed positive root
cover is already local. Its actual closed-point preimage lies over that
prime, and the root cover is the localization at this preimage. -/
theorem isLocalization_adjoinRootAtPrime_closedPoint
    {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime]
    {n : ℕ} (hn : 0 < n) (f : A) (hfP : f ∈ P) :
    let V := Localization.AtPrime P
    let C₀ := AdjoinRoot (X ^ n - C f)
    let B := AdjoinRoot (X ^ n - C (algebraMap A V f))
    let : Algebra C₀ B := rootBaseChangeRootAlgebra A V n f
    let : IsLocalRing B := isLocalRing_adjoinRoot_X_pow_sub_C hn
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff V P f).mpr hfP)
    let q := (IsLocalRing.maximalIdeal B).comap (algebraMap C₀ B)
    let : q.IsPrime := Ideal.comap_isPrime (IsLocalRing.maximalIdeal B) (algebraMap C₀ B)
    q.under A = P ∧ IsLocalization q.primeCompl B := by
  intro V C₀ B hCB hlocal q hq
  have : Module.FaithfullyFlat V B :=
    faithfullyFlat_adjoinRoot_X_pow_sub_C hn (algebraMap A V f)
  have hunder : q.under A = P := by
    ext a
    change algebraMap C₀ B (algebraMap A C₀ a) ∈
      IsLocalRing.maximalIdeal B ↔ a ∈ P
    rw [rootBaseChangeRootAlgebra_base A V n f a]
    change algebraMap A V a ∈
      (IsLocalRing.maximalIdeal B).comap (algebraMap V B) ↔ a ∈ P
    rw [IsLocalRing.maximalIdeal_comap]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff V P a
  refine ⟨hunder, ?_⟩
  let M := Algebra.algebraMapSubmonoid C₀ P.primeCompl
  have : IsLocalization M (C₀ ⊗[A] V) :=
    IsLocalization.tensor (R := A) (S := C₀) (A := V) P.primeCompl
  have : IsLocalization M B :=
    IsLocalization.isLocalization_of_algEquiv M (rootBaseChangeOverRootAlgEquiv A V n f)
  have hMle : M ≤ q.primeCompl := by
    rintro _ ⟨a, ha, rfl⟩
    change algebraMap A C₀ a ∉ q
    intro hmem
    have haUnder : a ∈ q.under A := hmem
    rw [hunder] at haUnder
    exact ha haUnder
  apply IsLocalization.of_le_of_exists_dvd M q.primeCompl hMle
  intro b hb
  have hbUnit : IsUnit (algebraMap C₀ B b) :=
    IsLocalRing.notMem_maximalIdeal.mp hb
  exact (IsLocalization.algebraMap_isUnit_iff (M := M)).mp hbUnit

/-- The original reduced-Cartier hypotheses produce the normalization DVR
at each generic boundary point. Its residue extension is trivial and its
ramification index is precisely the exponent, hence invertible in the
base residue field when the exponent is invertible in `A`.

The domain and DVR witnesses are outputs; neither normality nor a
comparison with an unspecified extension field is an input. -/
theorem standardKummerCover_reducedBoundary
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (f : A) (hf : f ∈ nonZeroDivisors A)
    [IsReduced (A ⧸ Ideal.span ({f} : Set A))]
    (P : Ideal A) [P.IsPrime]
    (hP : P ∈ (Ideal.span ({f} : Set A)).minimalPrimes)
    {n : ℕ} (hn : 0 < n) (hnUnit : IsUnit (n : A)) :
    let V := Localization.AtPrime P
    let B := AdjoinRoot (X ^ n - C (algebraMap A V f))
    let hvaluation :=
      AlgebraicGeometry.isDiscreteValuationRing_of_mem_minimalPrimes hf inferInstance hP V
    let : IsDomain V := hvaluation.choose
    let : IsDiscreteValuationRing V := hvaluation.choose_spec.1
    ∃ hdomain : IsDomain B,
      let : IsDomain B := hdomain
      ∃ hdvr : IsDiscreteValuationRing B,
        let : IsDiscreteValuationRing B := hdvr
        let : Module.FaithfullyFlat V B :=
          faithfullyFlat_adjoinRoot_X_pow_sub_C hn (algebraMap A V f)
        IsIntegralClosure B V (FractionRing B) ∧
          (IsLocalRing.maximalIdeal B).ramificationIdx V = n ∧
          Function.Bijective (IsLocalRing.ResidueField.map (algebraMap V B)) ∧
          IsUnit ((IsLocalRing.maximalIdeal B).ramificationIdx V :
            IsLocalRing.ResidueField V) := by
  intro V B hvaluation hdomainV hdvrV
  let π : V := algebraMap A V f
  have hπ : Prime π := hvaluation.choose_spec.2.prime
  refine ⟨isDomain_adjoinRoot_X_pow_sub_C_of_prime hn π hπ, ?_⟩
  intro hdomainB
  refine ⟨isDiscreteValuationRing_adjoinRoot_X_pow_sub_C_of_prime hn π hπ, ?_⟩
  intro hdvrB hflat
  have : Module.Finite V B :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ π _ ⟨hn.ne'⟩
  have : Algebra.IsIntegral V B := Algebra.IsIntegral.of_finite V B
  have hindex : (IsLocalRing.maximalIdeal B).ramificationIdx V = n :=
    ramificationIdx_adjoinRoot_uniformizer hn π hπ
  refine ⟨IsIntegralClosure.of_isIntegrallyClosed B V (FractionRing B), hindex, ?_, ?_⟩
  · exact residueFieldMap_bijective_adjoinRoot_X_pow_sub_C hn
      ((IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit)
  · rw [hindex]
    simpa only [map_natCast] using
      hnUnit.map ((IsLocalRing.residue V).comp (algebraMap A V))

end EtaleFundamentalGroups.Kummer
