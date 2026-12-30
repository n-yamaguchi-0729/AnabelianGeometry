/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.FiniteEtale.StalkFunctionFieldNormalization
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumFunctionField
public import Nyll.EtaleFundamentalGroups.Purity.SpecialLocal.DimensionTwo.IntegralClosure.HeightTwo
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.Normalization.IntegralClosure.BaseRingEquiv
public import Nyll.EtaleFundamentalGroups.Normalization.Localization.IntegralClosureAtPrimeEquiv
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.RingTheory.Localization.Fraction.FieldLocalization

/-!
# Connected normalizations across a punctured spectrum

This file isolates the connected part of the normalization construction for
a finite-etale cover of a punctured two-dimensional regular local spectrum.
The cover supplies a finite separable function-field extension, and its
stalks supply the codimension-one etaleness input for local purity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R]

/-- At a height-one prime of the local base, the normalization in the
function field of a connected punctured cover is etale. -/
theorem connectedPuncturedCover_localIntegralClosure_etale
    (hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞))
    (W : FiniteEtale (Scheme.puncturedSpectrum R)) [IsConnected W]
    (q : Ideal R) [q.IsPrime] (hq : q.height = 1) :
    let U := Scheme.puncturedSpectrum R
    let : IsIntegrallyClosed R :=
      _root_.isIntegrallyClosed_of_isRegularLocalRing R
    let hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [hdim]
      norm_num
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral U :=
      isIntegral_of_isOpenImmersion (Scheme.puncturedSpectrumInclusion R)
    let : IsNormalIntegral U := inferInstance
    let : IsLocallyNoetherian U := inferInstance
    let : Algebra R U.functionField :=
      puncturedSpectrumFunctionFieldAlgebraOfPositiveDimension R hpos
    let : IsFractionRing R U.functionField :=
      puncturedSpectrumFunctionField_isFractionRing_of_positiveDimension R hpos
    let : IsIntegral W.left :=
      EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField :=
      EtaleFundamentalGroups.finiteEtaleFunctionFieldAlgebra W
    let : Algebra R W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap R U.functionField)).toAlgebra
    let : IsScalarTower R U.functionField W.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : FiniteDimensional U.functionField W.left.functionField :=
      EtaleFundamentalGroups.finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable U.functionField W.left.functionField :=
      EtaleFundamentalGroups.isSeparable_functionField_of_finiteEtale_isConnected W
    let : Algebra (Localization.AtPrime q) W.left.functionField :=
      EtaleFundamentalGroups.localizationAtPrimeToExtensionAlgebra
        (K := U.functionField) (L := W.left.functionField) q
    Algebra.Etale (Localization.AtPrime q)
      (integralClosure (Localization.AtPrime q) W.left.functionField) := by
  intro U hClosed hpos hU hIntegralU hNormalU hNoetherianU algebraR_U
    hFractionU hIntegralW algebraU_W algebraR_W tower hFinite hSeparable algebraQ_W
  let X := Spec (.of R)
  let : Algebra R X.functionField :=
    AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of R)
  let K : Type u := U.functionField
  let L : Type u := W.left.functionField
  let : IsScalarTower R (Localization.AtPrime q) L :=
    EtaleFundamentalGroups.localizationAtPrimeToExtension_isScalarTower
      (K := K) (L := L) q
  have hmax : (IsLocalRing.maximalIdeal R).height = (2 : ℕ∞) := by
    have hcast :
        (((IsLocalRing.maximalIdeal R).height : ℕ∞) : WithBot ℕ∞) =
          ((2 : ℕ∞) : WithBot ℕ∞) := by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdim]
    exact WithBot.coe_eq_coe.mp hcast
  have hqmax : q ≠ IsLocalRing.maximalIdeal R := by
    intro h
    subst q
    rw [hmax] at hq
    norm_num at hq
  let p : PrimeSpectrum R := ⟨q, inferInstance⟩
  have hp : p ≠ IsLocalRing.closedPoint (CommRingCat.of R) := by
    intro h
    apply hqmax
    exact congrArg PrimeSpectrum.asIdeal h
  let x : U :=
    ⟨p, (Scheme.mem_puncturedSpectrumOpen_iff R p).2 hp⟩
  let stalkAlg : Algebra (U.presheaf.stalk x) L :=
    U.stalkExtensionAlgebra x L
  have hstalk : Algebra.Etale (U.presheaf.stalk x)
      (integralClosure (U.presheaf.stalk x) L) :=
    EtaleFundamentalGroups.integralClosure_functionField_etale_on_stalk_of_finiteEtale_isConnected
      W x
  let eCat : U.presheaf.stalk x ≅
      CommRingCat.of (Localization.AtPrime q) :=
    (Scheme.puncturedSpectrumOpen R).stalkIso x ≪≫
      Spec.stalkIso (.of R) p
  let e : Localization.AtPrime q ≃+* U.presheaf.stalk x :=
    eCat.symm.commRingCatIsoToRingEquiv
  have he : (algebraMap (U.presheaf.stalk x) L).comp e.toRingHom =
      algebraMap (Localization.AtPrime q) L := by
    apply IsLocalization.ringHom_ext q.primeCompl
    ext r
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime q) L r]
    change algebraMap K L
        (algebraMap (U.presheaf.stalk x) K
          (e (algebraMap R (Localization.AtPrime q) r))) =
      algebraMap K L (algebraMap R K r)
    congr 1
    change algebraMap (U.presheaf.stalk x) K
        (((Scheme.puncturedSpectrumOpen R).stalkIso x).inv
          ((Spec.stalkIso (.of R) p).inv
            (algebraMap R (Localization.AtPrime q) r))) =
      algebraMap R K r
    rw [Scheme.Opens.stalkIso_inv]
    let j : U ⟶ Spec (.of R) := Scheme.puncturedSpectrumInclusion R
    let hg := (genericPoint_spec U).specializes (show x ∈ Set.univ by trivial)
    change U.presheaf.stalkSpecializes hg
        (j.stalkMap x
          ((Spec.stalkIso (.of R) p).inv
            (algebraMap R (Localization.AtPrime q) r))) =
      (puncturedSpectrumFunctionFieldRingEquivOfPositiveDimension R hpos)
        (algebraMap R (Spec (.of R)).functionField r)
    refine (j.stalkSpecializes_stalkMap_apply
      (genericPoint U) x hg
      ((Spec.stalkIso (.of R) p).inv
        (algebraMap R (Localization.AtPrime q) r))).symm.trans ?_
    have hspec :
        (Spec.stalkIso (.of R) p).inv
            (algebraMap R (Localization.AtPrime q) r) =
          (Spec (.of R)).presheaf.germ ⊤ p trivial
            ((Scheme.ΓSpecIso (.of R)).inv r) := by
      have hRing :
          (Spec.stalkIso (.of R) p).inv.hom.comp
              (algebraMap R (Localization.AtPrime q)) =
            ((Spec (.of R)).presheaf.germ ⊤ p trivial).hom.comp
              (Scheme.ΓSpecIso (.of R)).inv.hom :=
        CommRingCat.hom_ext_iff.mp
          (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of R) p)
      exact DFunLike.congr_fun hRing r
    rw [hspec]
    change j.stalkMap (genericPoint U)
        (X.presheaf.stalkSpecializes
          (j.base.hom.map_specializes hg)
          (X.presheaf.germ ⊤ (j x) trivial
            ((Scheme.ΓSpecIso (.of R)).inv r))) =
      (puncturedSpectrumFunctionFieldRingEquivOfPositiveDimension R hpos)
        (algebraMap R (Spec (.of R)).functionField r)
    have hgerm :
        X.presheaf.stalkSpecializes (j.base.hom.map_specializes hg)
            (X.presheaf.germ ⊤ (j x) trivial ((Scheme.ΓSpecIso (.of R)).inv r)) =
          X.presheaf.germ ⊤ (j (genericPoint U)) trivial
            ((Scheme.ΓSpecIso (.of R)).inv r) :=
      DFunLike.congr_fun
        (CommRingCat.hom_ext_iff.mp
          (X.presheaf.germ_stalkSpecializes
            (show j x ∈ (⊤ : X.Opens) by trivial)
            (j.base.hom.map_specializes hg)))
        ((Scheme.ΓSpecIso (.of R)).inv r)
    rw [hgerm]
    exact (j.germ_stalkMap_apply (⊤ : X.Opens) (genericPoint U) (by trivial)
      ((Scheme.ΓSpecIso (.of R)).inv r)).trans
        (puncturedSpectrumFunctionFieldRingEquiv_apply_germ R hpos
          ((Scheme.ΓSpecIso (.of R)).inv r)).symm
  exact EtaleFundamentalGroups.integralClosure_etale_of_baseAndAmbientEquiv
    e (RingEquiv.refl L) he.symm hstalk

/-- The integral closure of a two-dimensional regular local domain in the
function field of a connected finite-etale cover of its punctured spectrum
is etale over the local domain. -/
theorem connectedPuncturedCover_integralClosure_etale
    (hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞))
    (W : FiniteEtale (Scheme.puncturedSpectrum R)) [IsConnected W] :
    let U := Scheme.puncturedSpectrum R
    let : IsIntegrallyClosed R :=
      _root_.isIntegrallyClosed_of_isRegularLocalRing R
    let hpos : (1 : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [hdim]
      norm_num
    let : Nonempty U :=
      Scheme.puncturedSpectrum_nonempty_of_one_le_ringKrullDim R hpos
    let : IsIntegral U :=
      isIntegral_of_isOpenImmersion (Scheme.puncturedSpectrumInclusion R)
    let : IsNormalIntegral U := inferInstance
    let : IsLocallyNoetherian U := inferInstance
    let : Algebra R U.functionField :=
      puncturedSpectrumFunctionFieldAlgebraOfPositiveDimension R hpos
    let : IsFractionRing R U.functionField :=
      puncturedSpectrumFunctionField_isFractionRing_of_positiveDimension R hpos
    let : IsIntegral W.left :=
      EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField :=
      EtaleFundamentalGroups.finiteEtaleFunctionFieldAlgebra W
    let : Algebra R W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap R U.functionField)).toAlgebra
    let : IsScalarTower R U.functionField W.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : FiniteDimensional U.functionField W.left.functionField :=
      EtaleFundamentalGroups.finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable U.functionField W.left.functionField :=
      EtaleFundamentalGroups.isSeparable_functionField_of_finiteEtale_isConnected W
    Algebra.Etale R (integralClosure R W.left.functionField) := by
  intro U hClosed hpos hU hIntegralU hNormalU hNoetherianU algebraR_U
    hFractionU hIntegralW algebraU_W algebraR_W tower hFinite hSeparable
  let K : Type u := U.functionField
  let L : Type u := W.left.functionField
  apply
    (open _root_.EtaleFundamentalGroups.SpecialLocalPurity in
      integralClosure_etale_of_isRegularLocalRing_dimension_two (K := K) hdim)
  intro q _ hq
  exact
    EtaleFundamentalGroups.localization_integralClosure_etale_of_local_integralClosure_etale
      (K := K) (L := L) q
      (connectedPuncturedCover_localIntegralClosure_etale R hdim W q hq)

end AlgebraicGeometry.FiniteEtale
