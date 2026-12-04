/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspNativeMetabelianDecomposition
public import Nyll.AnabelianGeometry.CuspidalInertia.CyclotomicType

/-! # Closed cusp inertia is of cyclotomic type and normally terminal -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia AnabelianGeometry.CuspidalInertia
open AnabelianGeometry.GeometricFundamentalGroup ProCGroups ProCGroups.ProC NeronModelInfra
open ProCGroups.FiniteStepSolvableQuotients ProCGroups.Abelian

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

namespace AnabelianGeometry.WeightFiltration

local instance compactClosedCuspCyclotomicKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (f : A →ₜ* B) :
    CompactSpace f.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker f).isClosedEmbedding_subtypeVal.compactSpace

variable
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C)
    [IsIntegral (pullback (specMap k κ) (i ≫ c))]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c))]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c))]
    [CompactSpace ↑(pullback (specMap k κ) (i ≫ c))]
    {L : Type} [Field L] [Algebra κ L] [IsCurveOver κ L]
    (M : CurveModel κ L)
    (eC : M.C ≅ pullback c (specMap k κ))
    (heC : eC.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : pullback (specMap k κ) (i ≫ c) ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    [Algebra L (pullback (specMap k κ) (i ≫ c)).functionField]
    (hfield : algebraMap L (pullback (specMap k κ) (i ≫ c)).functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [Algebra L Ω] [IsScalarTower L (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure L Ω] [IsGalois L Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [IsScalarTower κ L Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring L Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower κ p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    [Algebra k C.functionField] [Algebra C.functionField L] [Algebra C.functionField Ω]
    [IsScalarTower C.functionField L Ω] [IsScalarTower k C.functionField Ω]
    [IsSepClosure C.functionField Ω] [IsGalois C.functionField Ω]
    (hk : algebraMap k C.functionField = baseToFunctionField c)
    (hF : algebraMap C.functionField L = M.constantBaseEmbedding c eC)

include heC hj hproj hbase hfield hk hF in
/-- The forward implication of Proposition 5.4 at a chosen lift of a
closed cusp of the original curve. -/
theorem native_closedCusp_isCyclotomicType_and_isNormallyTerminal
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) (ell : ℕ) [Fact ell.Prime]
    (x₀ : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase)
    (hx₀ : M.pointEquivPlace x₀ ∈ M.openBoundaryPlaces j)
    (jgeom : Spec (.of L) ⟶ pullback (specMap k κ) (i ≫ c))
    (jarith : Spec (.of C.functionField) ⟶ U) :
    let Y := pullback (specMap k κ) (i ≫ c)
    let u := pullback.snd (specMap k κ) (i ≫ c)
    let xi := Y.genericExtensionMorphism Ω
    ∀ (_hconst : xi ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
      (hactual : (xi ≫ u) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
        ((nonempty_fiber_iso ((xi ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
      (_hchart : xi ≫ 𝟙 Y = ξ L Ω ≫ jgeom)
      (_hpoint : (ξ L Ω ≫ jgeom) ≫ u = ξ C.functionField Ω ≫ jarith),
    let v : M.openBoundaryPlaces j := ⟨M.pointEquivPlace x₀, hx₀⟩
    let q := arithmeticFundamentalGroupHom k κ (i ≫ c) (xi ≫ u)
    let r := arithmeticProPMetabelianProjection ell q
    let E := geometricProPMetabelianKernelEquiv k κ U (i ≫ c) xi ell
    let G := Aut (fiber xi)
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let : TotallyDisconnectedSpace (MaxSolvQuot P 2) :=
      ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
        (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))
    let : TotallyDisconnectedSpace r.toMonoidHom.ker := E.toHomeomorph.totallyDisconnectedSpace
    let hP := HasOpenNormalBasisInClass.of_surjective (FiniteGroupClass.pGroup_formation ell)
      (proPMetabelian_hasPGroupOpenNormalBasis ell (Aut (fiber xi)))
      (ContinuousMonoidHom.toContinuousMonoidHom E) E.surjective
    let μ := proPMetabelianMk ell (Aut (fiber xi))
    let J := (genericPlaceInertia Y v.val (Q v)).map μ.toMonoidHom
    ∀ (I : ClosedSubgroup r.toMonoidHom.ker), I.toSubgroup = J.map E.toMonoidHom →
      IsCyclotomicType ell r hP I ∧ IsNormallyTerminal I.toSubgroup := by
  intro Y u xi hconst hactual halign hchart hpoint v q r E G P hdiscG hdisc hP μ J I hI
  let ι := r.toMonoidHom.ker.subtype.comp E.toMonoidHom
  have hJI : (I : Subgroup _).map r.toMonoidHom.ker.subtype = J.map ι := by
    rw [hI, Subgroup.map_map]
  obtain ⟨_, _, _, _, hopen⟩ :=
    native_closedCusp_metabelianDecomposition_eq_normalizer_and_openImage k κ c i M eC heC j hj
      hproj hbase hfield Q hk hF hthree ell x₀ hx₀ jgeom jarith hconst hactual halign hchart hpoint
  let b := μ.comp (boundaryPlaceInertiaLift M j hj hfield Q v)
  let ψ := (ContinuousMonoidHom.toContinuousMonoidHom E).comp b
  have hb : b.toMonoidHom.range = J :=
    (MonoidHom.range_comp μ.toMonoidHom _).trans
      (congrArg (fun A => A.map μ.toMonoidHom) (boundaryPlaceInertiaLift_range M j hj hfield Q v))
  have hψ : ψ.toMonoidHom.range = (I : Subgroup _) :=
    (MonoidHom.range_comp E.toMonoidHom b.toMonoidHom).trans
      ((congrArg (fun A => A.map E.toMonoidHom) hb).trans hI.symm)
  refine ⟨(isCyclotomicType_iff_roots_action ell r hP I ψ hψ).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [hJI]
    exact hopen
  · intro γ hγ t
    rw [hJI] at hγ
    obtain ⟨_, _, _, _, _, _, _, h⟩ :=
      metabelian_boundary_inertia_normalizer_root_action_of_alignedComparison
        k κ c i M eC heC j hj hproj hbase hfield Q hthree ell hconst hactual halign v γ hγ
    have hc : geometricProPMetabelianConjugation k κ U (i ≫ c) xi ell γ (b t) =
        b (primeToRootsCoefficientMap κ κ (r γ).toRingHom t) := h t
    exact (congrArg (fun a => (E a : ArithmeticProPMetabelianQuotient ell q)) hc.symm).trans
      (geometricProPMetabelianConjugation_apply k κ U (i ≫ c) xi ell γ (b t))
  · have : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
    have : Nontrivial (M.openBoundaryPlaces j) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) G)
    have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
      isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
        (FiniteGroupClass.pGroup_hereditary ell)
    have hnorm : Subgroup.normalizer (J : Set (MaxSolvQuot P 2)) = J := by
      let B := genericPlaceInertia Y v.val (Q v)
      change Subgroup.normalizer (B.map μ.toMonoidHom : Set (MaxSolvQuot P 2)) = B.map μ.toMonoidHom
      rw [show B.map μ.toMonoidHom = (B.map π.toMonoidHom).map (toMaxSolvQuot P 2) from
        (Subgroup.map_map B (toMaxSolvQuot P 2) π.toMonoidHom).symm]
      exact curve_metabelian_boundaryInertia_self_normalizing
        M j hj hfield v w hw.symm (Q v) ell P π hπ
    unfold IsNormallyTerminal
    rw [hI, ← Subgroup.map_normalizer_eq_of_bijective J E.bijective, hnorm]

end AnabelianGeometry.WeightFiltration
