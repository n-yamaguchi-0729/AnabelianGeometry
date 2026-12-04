module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.GroupTheory.PrimeTorsionCriterion
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurvePrimeToCharTorsion
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCharacteristicPrimaryTorsion
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperSigmaAbFaithfulness
public import Nyll.ProCGroups.Abelian.SigmaCenterCriterion
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCurveTorsionFree

/-!
# Proper curve ab-torsion-freeness in every characteristic

Prime-to-characteristic torsion is detected in the already constructed actual p-adic
product. Characteristic-primary torsion is excluded by actual global Witt H1 lifting. The
connected-cover proof below reuses the existing proper curve owner verbatim except for the
generalized abelianization supplier.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual full proper curve abelianization is torsion-free in every characteristic. -/
theorem isMulTorsionFree_abelianization_fundamentalGroup_proper_curve_allChar
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ M.C) :
    IsMulTorsionFree (TopologicalAbelianization (Aut (FiniteEtale.fiber geom))) := by
  apply ProCGroups.isMulTorsionFree_of_prime_torsion_trivial
  intro p hp a ha
  let : Fact p.Prime := ⟨hp⟩
  by_cases hz : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
    exact proper_curve_abelianization_eq_one_of_pow_prime M p geom a ha
  · have : CompactSpace M.C := QuasiCompact.compactSpace_of_compactSpace M.toBase
    exact GeometricFundamentalGroup.curve_abelianization_eq_one_of_pow_prime_of_isUnit
      M (𝟙 M.C) p (isUnit_iff_ne_zero.mpr hz) geom a ha

/-- Every actual open subgroup is the group of a constructed proper connected cover. -/
theorem isAbTorsionFree_fundamentalGroup_proper_curve_allChar
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ M.C) :
    IsAbTorsionFree (Aut (FiniteEtale.fiber geom)) := by
  intro H
  have : IsTopologicalGroup H := by
    change IsTopologicalGroup ↥(H : Subgroup (Aut (FiniteEtale.fiber geom)))
    infer_instance
  obtain ⟨A, hA, geomA, _, eA, _⟩ :=
    FiniteEtale.exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup geom H
  have : IsConnected A := FiniteEtale.isConnected_of_connectedSpace_left A
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let : Algebra K A.left.functionField :=
    (baseToFunctionField (show A.left ⟶ Spec (.of K) from A.hom ≫ M.toBase)).toAlgebra
  obtain ⟨hC, hFT, N, i, _, _⟩ := exists_curveModel_of_connected_finiteEtale M A
  let E : FiniteEtale N.C ≌ FiniteEtale A.left :=
    MorphismProperty.Over.pullbackIso
      (@IsFiniteEtale : MorphismProperty Scheme) ⊤ i
  have : (FiniteEtale.pullback i.inv).IsEquivalence := E.isEquivalence_functor
  let e : H ≃ₜ* Aut (FiniteEtale.fiber (geomA ≫ i.inv)) :=
    eA.symm.trans (FiniteEtale.fundamentalGroupEquivOfPullbackEquivalence i.inv geomA)
  have : IsMulTorsionFree
      (TopologicalAbelianization (Aut (FiniteEtale.fiber (geomA ≫ i.inv)))) :=
    isMulTorsionFree_abelianization_fundamentalGroup_proper_curve_allChar N (geomA ≫ i.inv)
  exact (ProCGroups.Abelian.TopologicalAbelianization.congr e).symm.isMulTorsionFree

/-- The actual proper mixed-Sigma quotient has no torsion and trivial center,
with all group-theoretic inputs proved from the original curve. -/
theorem proper_curve_mixedSigma_torsionFree_centerFree_allChar
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ M.C) :
    IsTorsionFreeGroup (MixedAbelianProSigma.Quotient
        (G := Aut (FiniteEtale.fiber geom)) sigma) ∧
      Subgroup.center (MixedAbelianProSigma.Quotient
        (G := Aut (FiniteEtale.fiber geom)) sigma) = ⊥ := by
  let G := ProfiniteGrp.of (Aut (FiniteEtale.fiber geom))
  have hG := isAbTorsionFree_fundamentalGroup_proper_curve_allChar M geom
  exact ⟨MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma G hG,
    MixedAbelianProSigma.center_eq_bot_quotient_of_isAbTorsionFree_of_isSigmaAbFaithful
      sigma G hG (isSigmaAbFaithful_fundamentalGroup_proper_hyperbolic M hg sigma hsigma geom)⟩

end AnabelianGeometry
