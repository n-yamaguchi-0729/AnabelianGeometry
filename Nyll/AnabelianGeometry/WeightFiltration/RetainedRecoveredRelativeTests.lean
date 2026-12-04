/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RetainedRecoveredCandidateKernel
public import Nyll.AnabelianGeometry.CuspidalInertia.PrimaryKernelRelativeTest
public import Nyll.AnabelianGeometry.WeightFiltration.RecoveredCandidateFiniteRefinement
public import Nyll.AnabelianGeometry.WeightFiltration.RecoveredCoverRelativeKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RecoveredCoverConstantSquare

/-!
# Original relative tests from retained primary candidate kernels

The actual compactification kernel is carried into an arbitrary abelian pro-p test group by
the original cover projection. The candidate coefficient is mapped back to its original
retained value.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups TopologicalSpace
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra SchemeTheory

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  placeConstantAmbientTower

variable
    (k E κ : Type) [Field k] [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))

variable
    [IsIntegral (Limits.pullback (specMap k κ) f : Scheme)] [IsNormalIntegral (Limits.pullback
      (specMap k κ) f : Scheme)] [IsLocallyNoetherian (Limits.pullback (specMap k κ) f : Scheme)]
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)] [CompactSpace (Limits.pullback
      (specMap k κ) f : Scheme)]
    [Algebra κ ((Limits.pullback (specMap k κ) f : Scheme)).functionField] [IsCurveOver κ
      ((Limits.pullback (specMap k κ) f : Scheme)).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra ((Limits.pullback (specMap k κ) f : Scheme)).functionField Ω] [IsSepClosure
      ((Limits.pullback (specMap k κ) f : Scheme)).functionField Ω]
    [Algebra κ Ω] [IsScalarTower κ ((Limits.pullback (specMap k κ) f : Scheme)).functionField Ω]
    (M : CurveModel κ ((Limits.pullback (specMap k κ) f : Scheme)).functionField)
    (jU : (Limits.pullback (specMap k κ) f : Scheme) ⟶ M.C) [IsOpenImmersion jU]
    [QuasiCompact jU] [QuasiSeparated jU]
    (hjU : DenseRange jU)
    (hfield : algebraMap ((Limits.pullback (specMap k κ) f : Scheme)).functionField
      ((Limits.pullback (specMap k κ) f : Scheme)).functionField =
      (jU.functionFieldMap hjU).comp M.ffEquiv.toRingHom)
    (hUbase : jU ≫ M.toBase = Limits.pullback.fst (specMap k κ) f)
    (Qfamily : ∀ p : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [hQfamily : ∀ p, (Qfamily p).IsMaximal]

local notation "retainedPoint" =>
  Scheme.genericExtensionMorphism (Limits.pullback (specMap k κ) f : Scheme) Ω

include hjU hfield hUbase in
/-- The original retained candidate passes the specified recovered cover test. -/
theorem retainedCandidate_mem_relativeRelation
    {C N : Scheme} [CompactSpace N] [QuasiSeparatedSpace N]
    (c : C ⟶ Spec (.of E)) (j : N ⟶ C) [IsOpenImmersion j]
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (a : N ⟶ X) [IsFiniteEtale a]
    (ha : a ≫ f = (j ≫ c) ≫ specMap k E)
    (W : FiniteEtale (Limits.pullback (specMap k κ) f : Scheme)) [IsConnected W]
    [IsIntegral W.left] [Algebra W.left.functionField Ω]
    [IsSepClosure W.left.functionField Ω]
    (w : (fiber retainedPoint).obj W)
    (hw : W.left.genericExtensionMorphism Ω =
      (fiberObjEquivHom retainedPoint
        W w).left)
    (R : Limits.pullback (specMap E κ) (j ≫ c) ≅ W.left)
    (hscheme : (R.hom ≫ W.hom) ≫ Limits.pullback.snd (specMap k κ) f =
      Limits.pullback.snd (specMap E κ) (j ≫ c) ≫ a)
    (hRbase : (R.hom ≫ W.hom) ≫ Limits.pullback.fst (specMap k κ) f =
      Limits.pullback.fst (specMap E κ) (j ≫ c))
    (p : ℕ) [Fact p.Prime]
    {Q B : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (π : π₁ᵉᵗ(retainedPoint) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (H : OpenSubgroup (MaxSolvQuot Q 2))
    (hfirst : topDerivedTop Q 1 ≤
      (H : Subgroup (MaxSolvQuot Q 2)).comap (toMaxSolvQuot Q 2))
    (hstab : MulAction.stabilizer π₁ᵉᵗ(retainedPoint) w =
      (proPMetabelianCoverPreimage π H : Subgroup π₁ᵉᵗ(retainedPoint)))
    (β : π₁ᵉᵗ(retainedPoint ≫ Limits.pullback.snd (specMap k κ) f) →ₜ* B)
    (hβsurj : Function.Surjective β) (qB : B →ₜ* Gal(κ/k))
    (hβ : ∀ γ, qB (β γ) =
      arithmeticFundamentalGroupHom k κ f
        (retainedPoint ≫ Limits.pullback.snd (specMap k κ) f) γ)
    (ι : MaxSolvQuot Q 2 →ₜ* B) (hι : Function.Injective ι)
    (hdiagram : ∀ g : π₁ᵉᵗ(retainedPoint),
      β (fundamentalGroupHom (Limits.pullback.snd (specMap k κ) f) retainedPoint g) =
        ι (toMaxSolvQuot Q 2 (π g)))
    (J : ClosedSubgroup B)
    (hN : IsOpen ((Subgroup.normalizer (J : Set B)).map qB.toMonoidHom : Set Gal(κ/k)))
    (psiH : (primeToRootsSystem κ κ).inverseLimit →*
      (H : Subgroup (MaxSolvQuot Q 2)))
    (hcycl : ∀ γ ∈ Subgroup.normalizer (J : Set B), ∀ t,
      ι (psiH (primeToRootsCoefficientMap κ κ (qB γ).toRingHom t)) =
        γ * ι (psiH t) * γ⁻¹)
    {A : Type 1} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (test : (H : Subgroup (MaxSolvQuot Q 2)) →ₜ* A)
    (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A) (T : Set A)
    (hboundary : ∀ v : (proPMetabelianCoverPreimage π H : Subgroup π₁ᵉᵗ(retainedPoint)),
      (v : π₁ᵉᵗ(retainedPoint)) ∈ conjugacySaturation (⋃ q : M.openBoundaryPlaces jU,
        (show Subgroup π₁ᵉᵗ(retainedPoint) from genericPlaceInertia
          (Limits.pullback (specMap k κ) f : Scheme) q.val (Qfamily q)).carrier) →
        test (proPMetabelianCoverProjection π H v) ∈ T) :
    ∀ t, test (psiH t) ∈ (Subgroup.closure T).topologicalClosure := by
  classical
  let xi := retainedPoint
  obtain ⟨F, hF, hjF, hgeo, eCover, he, hkernel⟩ :=
    exists_finiteIntermediateField_retainedCandidate_primaryKernel
      k E κ X f c j a ha xi W w hw R hscheme p π hπ H hfirst hstab
      β hβsurj qB hβ ι hι hdiagram J hN psiH hcycl
  let : FiniteDimensional E F := hF
  let phiF := specMap E F
  let NF : Scheme := Limits.pullback phiF (j ≫ c)
  let CF : Scheme := Limits.pullback c phiF
  let cF : CF ⟶ Spec (.of F) := Limits.pullback.snd c phiF
  let jF : NF ⟶ CF :=
    coefficientModelMap phiF c j ≫ (Limits.pullbackSymmetry phiF c).hom
  let RF : Limits.pullback (specMap F κ) (jF ≫ cF) ≅ W.left :=
    Limits.pullback.congrHom rfl hjF ≪≫
      constantFieldTowerIso E κ F N (j ≫ c) ≪≫ R
  let Y : Scheme := Limits.pullback (specMap F κ) (jF ≫ cF)
  let : IsIntegral Y := IsIntegral.of_isIso RF.inv
  let x : Spec (.of Ω) ⟶ Y := W.left.genericExtensionMorphism Ω ≫ RF.inv
  let Cbar : Scheme := Limits.pullback (specMap F κ) cF
  let cbar : Cbar ⟶ Spec (.of κ) := Limits.pullback.fst (specMap F κ) cF
  let jbar : Y ⟶ Cbar := coefficientModelMap (specMap F κ) cF jF
  let aGeo : Y ⟶ (Limits.pullback (specMap k κ) f : Scheme) := RF.hom ≫ W.hom
  let : IsFiniteEtale (show W.left ⟶ (Limits.pullback (specMap k κ) f : Scheme) from W.hom) :=
    W.prop
  let : IsIso (show Y ⟶ W.left from RF.hom) := RF.isIso_hom
  let hRFet : IsFiniteEtale (show Y ⟶ W.left from RF.hom) :=
    @IsFiniteEtale.mk _ _ _ inferInstance inferInstance
  let : IsFiniteEtale aGeo :=
    MorphismProperty.comp_mem (show MorphismProperty Scheme from @IsFiniteEtale)
      (show Y ⟶ W.left from RF.hom)
      (show W.left ⟶ (Limits.pullback (specMap k κ) f : Scheme) from W.hom)
      hRFet W.prop
  let : IsIntegral (Limits.pullback cF (specMap F κ)) :=
    isIntegral_pullback_Spec_field F cF (specMap F κ)
  let : IsIntegral Cbar :=
    IsIntegral.of_isIso (Limits.pullbackSymmetry cF (specMap F κ)).hom
  let : IsOpenImmersion jF := by
    dsimp only [jF]
    let : IsOpenImmersion (coefficientModelMap phiF c j) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := (show MorphismProperty Scheme from @IsOpenImmersion))
        (coefficientBaseChange_isPullback phiF c j).flip inferInstance
    infer_instance
  let : IsOpenImmersion jbar :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @IsOpenImmersion))
      (coefficientBaseChange_isPullback (specMap F κ) cF jF).flip inferInstance
  have hRFbase : aGeo ≫ Limits.pullback.fst (specMap k κ) f =
      Limits.pullback.fst (specMap F κ) (jF ≫ cF) := by
    exact refinedRecovery_constantSquare E κ F (j ≫ c) R
      W.hom (Limits.pullback.fst (specMap k κ) f) hRbase jF cF hjF
  have hjbar : jbar ≫ cbar = aGeo ≫ jU ≫ M.toBase := by
    calc
      jbar ≫ cbar = Limits.pullback.fst (specMap F κ) (jF ≫ cF) :=
        Limits.pullback.lift_fst _ _ _
      _ = aGeo ≫ Limits.pullback.fst (specMap k κ) f := hRFbase.symm
      _ = aGeo ≫ (jU ≫ M.toBase) := congrArg (fun q => aGeo ≫ q) hUbase.symm
  have hrelative := finiteEtale_relativeRelation_eq_compactificationKernel_at_point
    M jU hjU hfield Qfamily aGeo cbar jbar hjbar x hgeo
  let S : Set π₁ᵉᵗ(xi) := conjugacySaturation
    (⋃ p : M.openBoundaryPlaces jU, (show Subgroup π₁ᵉᵗ(xi) from
        genericPlaceInertia (Limits.pullback (specMap k κ) f : Scheme) p.val (Qfamily p)).carrier)
  let i : π₁ᵉᵗ(x) →* π₁ᵉᵗ(xi) :=
    (pointedFundamentalGroupHom aGeo x xi hgeo).toMonoidHom
  have hrelative' :
      (Subgroup.closure {v : π₁ᵉᵗ(x) | i v ∈ S} ⊔
        commutator π₁ᵉᵗ(x)).topologicalClosure =
      ((compactificationAbelianizationMap jbar x).toMonoidHom.ker).comap
        (TopologicalAbelianization.mk π₁ᵉᵗ(x)) := hrelative
  let : Smooth cbar := inferInstance
  let : IsLocallyNoetherian Cbar := LocallyOfFiniteType.isLocallyNoetherian cbar
  let : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral Cbar := IsNormalIntegral.of_stalks Cbar
    (fun y => (Smooth.isDomain_and_isIntegrallyClosed_stalk cbar y).2)
  let compactMap := fundamentalGroupHom jbar x
  have hsurj : Function.Surjective compactMap :=
    fundamentalGroupHom_surjective_of_isOpenImmersion jbar x
  have hrel : compactMap.toMonoidHom.ker ≤
      (Subgroup.closure {v : π₁ᵉᵗ(x) | i v ∈ S} ⊔ commutator π₁ᵉᵗ(x)).topologicalClosure := by
    intro v hv
    apply hrelative'.ge
    change TopologicalAbelianization.mk _ (compactMap v) = 1
    rw [show compactMap v = 1 from hv, map_one]
  let ftest := test.comp ((proPMetabelianCoverProjection π H).comp
    (ContinuousMonoidHom.toContinuousMonoidHom eCover))
  have hST : ∀ v ∈ {v : π₁ᵉᵗ(x) | i v ∈ S}, ftest v ∈ T := by
    intro v hv
    apply hboundary (eCover v)
    change (eCover v : π₁ᵉᵗ(xi)) ∈ S
    rw [he]
    exact hv
  intro t
  have htest := primaryKernel_image_mem_closed_span_of_relativeRelation p compactMap hsurj
    {v : π₁ᵉᵗ(x) | i v ∈ S} hrel ftest hA T hST _ (hkernel t)
  change AbelianProPQuotient.lift p
    (test.comp ((proPMetabelianCoverProjection π H).comp
      (ContinuousMonoidHom.toContinuousMonoidHom eCover))) hA
    ((retainedCoverCoefficientEquivOfIdentifications p π hπ H hfirst eCover
      (ContinuousMulEquiv.refl _)).symm
        (TopologicalAbelianization.mk _ (psiH t))) ∈ _ at htest
  rw [retainedCoverCoefficient_inverse_test_value] at htest
  exact htest

end AnabelianGeometry.WeightFiltration
