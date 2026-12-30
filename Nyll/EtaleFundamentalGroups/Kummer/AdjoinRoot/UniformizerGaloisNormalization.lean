/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Completions.StandardDVF.Completion
public import Nyll.EtaleFundamentalGroups.Completions.StandardDVF.CompletionAdic
public import Nyll.EtaleFundamentalGroups.GenericTensor.FieldComponent.Basic
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.UniformizerCompletion
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.UniformizerCompletionTower
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.UniformizerGenericFiber
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.UniformizerNormalizationEtale
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.HigherRadical.ActualTensor.ComponentPrescribedExponent
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.RootTensor.GaloisPrimeTo
public import Nyll.EtaleFundamentalGroups.Kummer.GenericTensor.IntegralClosure.Product
public import Nyll.EtaleFundamentalGroups.Kummer.GenericTensor.Refinement.NormalizationLocal
public import Nyll.EtaleFundamentalGroups.Kummer.LocalGeometry.HeightOne.RootCompletionBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.NormalizationEtale
public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.HigherRadical
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Prime-to-p Galois normalization over an arbitrary DVR

For a finite Galois extension of the fraction field with degree prime to
the positive residue characteristic, adjoining a uniformizer root of that
degree removes ramification in the entire generic tensor product. The root
extension is itself finite separable of precisely that degree.

The proof passes to the actual standard completion, applies the complete
tame tensor theorem at every refined component, and descends étaleness by
faithful flatness. Neither completeness nor Henselianity is assumed of the
original DVR. The normalization and its generic-fibre identification are
constructed from the original extension.

This is the local normalized base-change calculation in Stacks Project
58.30.3, https://stacks.math.columbia.edu/tag/0C0R. Passing from these local
normalizations to a global smooth proper cover is a separate step.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open scoped TensorProduct

universe uV uL

/-- A positive multiple of the prime-to-p Galois degree removes ramification
in each literal generic tensor component over an arbitrary root DVR. -/
theorem integralClosure_uniformizerRootTensorComponent_etale_of_galois_degree_coprime
    (V : Type uV) (L : Type uL)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field L] [Algebra (FractionRing V) L]
    [FiniteDimensional (FractionRing V) L] [IsGalois (FractionRing V) L]
    (p : ℕ) (hp : p.Prime) [CharP (V ⧸ IsLocalRing.maximalIdeal V) p]
    (hdegree : Nat.Coprime (Module.finrank (FractionRing V) L) p)
    (π : V) (hπ : Prime π) (n : ℕ) (hn : 0 < n)
    (hdiv : Module.finrank (FractionRing V) L ∣ n) :
    let W := AdjoinRoot (X ^ n - C π)
    let : IsDomain W := isDomain_adjoinRoot_X_pow_sub_C_of_prime hn π hπ
    let : IsDiscreteValuationRing W :=
      isDiscreteValuationRing_adjoinRoot_X_pow_sub_C_of_prime hn π hπ
    let : Module.FaithfullyFlat V W := faithfullyFlat_adjoinRoot_X_pow_sub_C hn π
    let Kroot := FractionRing W
    let : Algebra (FractionRing V) Kroot := FractionRing.liftAlgebra V Kroot
    ∀ (m : Ideal (Kroot ⊗[FractionRing V] L)) [m.IsMaximal],
      let M := GenericTensorFieldComponent m
      let : Algebra W M := genericTensorFieldComponentLeftScalarAlgebra (R := W) m
      Algebra.Etale W (integralClosure W M) := by
  refine integralClosure_uniformizerRootTensorComponent_etale_of_completed V L π hπ n hn ?_
  intro K H Khat aKKhat πhat hπhat Rhat hDomain Fhat aKhatF aKF q hq
  let Vhat := H.valuationSubring
  let : Algebra V Vhat := standardDVFCompletionValuationSubringAlgebra V K
  have : IsLocalHom (algebraMap V Vhat) := standardDVRToCompletion_isLocalHom V K
  have hCharV : CharP (IsLocalRing.ResidueField V) p :=
    inferInstanceAs (CharP (V ⧸ IsLocalRing.maximalIdeal V) p)
  have : CharP H.residueField p :=
    ((IsLocalRing.ResidueField.map (algebraMap V Vhat)).charP_iff
      (RingHom.injective _) p).mp hCharV
  exact integralClosure_completeDVFRootTensorComponent_etale_of_galois_degree_coprime
    (K₀ := K) (L := L) H p hp hdegree πhat hπhat n hn hdiv q

/-- The Galois degree itself gives an actual finite separable root extension
over which the normalization of the whole generic tensor product is finite
étale, with that tensor product as its generic fibre. -/
theorem finiteEtale_uniformizerGaloisDegreeRoot_normalization
    (V : Type uV) (L : Type uL)
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field L] [Algebra (FractionRing V) L]
    [FiniteDimensional (FractionRing V) L] [IsGalois (FractionRing V) L]
    (p : ℕ) (hp : p.Prime) [CharP (V ⧸ IsLocalRing.maximalIdeal V) p]
    (hdegree : Nat.Coprime (Module.finrank (FractionRing V) L) p)
    (π : V) (hπ : Prime π) :
    let n := Module.finrank (FractionRing V) L
    let hn : 0 < n := Module.finrank_pos
    let W := AdjoinRoot (X ^ n - C π)
    let : IsDomain W := isDomain_adjoinRoot_X_pow_sub_C_of_prime hn π hπ
    let : IsDiscreteValuationRing W :=
      isDiscreteValuationRing_adjoinRoot_X_pow_sub_C_of_prime hn π hπ
    let : Module.FaithfullyFlat V W := faithfullyFlat_adjoinRoot_X_pow_sub_C hn π
    let Kroot := FractionRing W
    let : Algebra (FractionRing V) Kroot := FractionRing.liftAlgebra V Kroot
    let G := Kroot ⊗[FractionRing V] L
    let : Algebra W G := genericTensorProductLeftScalarAlgebra
    Module.Finite (FractionRing V) Kroot ∧
      Algebra.IsSeparable (FractionRing V) Kroot ∧
        Module.finrank (FractionRing V) Kroot = n ∧
          Module.Finite W (integralClosure W G) ∧
            Algebra.Etale W (integralClosure W G) ∧
              Nonempty (Kroot ⊗[W] integralClosure W G ≃ₐ[Kroot] G) := by
  intro n hn W hDomainW hDvrW hFlatW Kroot aKKroot G aWG
  let K := FractionRing V
  have hnResidueUnit : IsUnit (n : V ⧸ IsLocalRing.maximalIdeal V) :=
    (CharP.isUnit_natCast_iff hp).mpr (hp.coprime_iff_not_dvd.mp hdegree.symm)
  have hnUnit : IsUnit (n : V) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    exact hnResidueUnit.ne_zero
  obtain ⟨hBaseFinite, hBaseSeparable, hBaseDegree⟩ :=
    uniformizerRoot_fractionField_finiteSeparable_degree hn hnUnit π hπ
  have hEtale : Algebra.Etale W (integralClosure W G) := by
    apply integralClosure_genericTensorProduct_etale
    intro m hm
    exact integralClosure_uniformizerRootTensorComponent_etale_of_galois_degree_coprime
      V L p hp hdegree π hπ n hn (dvd_refl n) m
  exact ⟨hBaseFinite, hBaseSeparable, hBaseDegree,
    finiteEtale_genericTensorProduct_of_etale W K Kroot L hEtale⟩

end EtaleFundamentalGroups.Kummer
