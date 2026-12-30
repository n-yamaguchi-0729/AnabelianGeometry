/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveInertiaFreeBasis
public import Nyll.ProCGroups.Completion.ActualFreeProPBasisNormalizerImage

/-! # The actual curve inertia image is self-normalizing in its metabelian quotient

The original cusp supplies its primitive free-basis generator. The whole
original inertia image is transported through the actual metabelian quotient;
self-normalization is a conclusion, with no group-theoretic input assumption.
-/

public section

noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.FreeProC
open ProCGroups.Completion ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.GeometricFundamentalGroup

local instance curveNormalizerMetabelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (MaxSolvQuot G 2) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := G) (m := 2))

/-- The original cusp's entire metabelian inertia image equals its geometric normalizer. -/
theorem curve_metabelian_boundaryInertia_self_normalizing
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hj : DenseRange j) [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    (v w : M.openBoundaryPlaces j) (hvw : v ≠ w)
    [Algebra v.val.toValuationSubring Ω] [IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω] [IsScalarTower K v.val.toValuationSubring Ω]
    (Q : Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω)) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime]
    (P : Type 1) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
    let ξ := η ≫ X.fromSpecStalk (genericPoint X)
    ∀ (π : Aut (FiniteEtale.fiber ξ) →ₜ* P),
      IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom →
      Subgroup.normalizer
        (((genericPlaceInertia X v.val Q).map π.toMonoidHom).map
          (toMaxSolvQuot P 2) : Set (MaxSolvQuot P 2)) =
        ((genericPlaceInertia X v.val Q).map π.toMonoidHom).map (toMaxSolvQuot P 2) := by
  intro η ξ π hπ
  obtain ⟨I, μ, hcard, hμ, i, hgen⟩ :=
    exists_freeProPBasis_generating_boundaryInertia M j hj hfield v w hvw Q p P π hπ
  have himage : ((genericPlaceInertia X v.val Q).map π.toMonoidHom).map
      (toMaxSolvQuot P 2) =
      (Subgroup.zpowers (toMaxSolvQuot P 2 (μ i))).topologicalClosure := by
    exact (congrArg (fun J : Subgroup P => J.map (toMaxSolvQuot P 2)) hgen).symm.trans
      (map_closedCyclic_eq_of_proP p hμ.hasOpenNormalBasisInClass
        (metabelian_hasPGroupOpenNormalBasis P p hμ.hasOpenNormalBasisInClass)
        (continuousToMaxSolvQuot P 2) (μ i))
  rw [himage]
  exact actualFreeProPBasis_closedCyclic_self_normalizing hμ hcard i

end AnabelianGeometry.GeometricFundamentalGroup
