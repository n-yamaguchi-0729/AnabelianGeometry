/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.JacobianVarieties.Kummer.AbelJacobiTate
public import Nyll.JacobianVarieties.Picard.AbelJacobi.UnpointedAbelJacobi
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence

/-!
# The original unpointed Jacobian's Abel--Jacobi fundamental-group map

The full Tate comparison for the actual pointed Picard presentation implies
surjectivity of the original Abel--Jacobi fundamental-group map. Its existing
comparison isomorphism transfers the result to the same canonical unpointed
Jacobian used by the Albanese factorization and point-separation theorems.
-/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.RelPicard AlgebraicCurve NeronModelInfra GoodReductionJacobian
open ProCGroups.Abelian

namespace JacobianVarieties.Picard.Unpointed

universe u

/-- The actual Abel--Jacobi map into the fixed unpointed Jacobian induces
a surjection on the original geometric fundamental groups. -/
theorem abelJacobi_fundamentalGroupHom_surjective
    {K F : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase]
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ M.C) :
    Function.Surjective (fundamentalGroupHom (abelJacobi M.toBase ε).val xi) := by
  let P : PointedAbelJacobiData M.toBase ε := pointedAbelJacobiData M.toBase ε
  let e : Jacobian K M.toBase ≅ P.designation.P := abelJacobiComparison M.toBase ε
  have : Smooth (toBase K M.toBase) := smooth K M.toBase
  have : IsProper (toBase K M.toBase) := proper K M.toBase
  have : GeometricallyConnected (toBase K M.toBase) := geometricallyConnected K M.toBase
  have : ConnectedSpace (Jacobian K M.toBase) :=
    GeometricallyConnected.connectedSpace (toBase K M.toBase) (toBase K M.toBase).isOpenMap
  have he : e.inv ≫ toBase K M.toBase = P.designation.toBase := by
    rw [← pointedComparison_over M.toBase ε P.representation]
    exact e.inv_hom_id_assoc _
  have : Smooth P.designation.toBase := by rw [← he]; infer_instance
  have : IsProper P.designation.toBase := by rw [← he]; infer_instance
  have : MorphismProperty.RespectsIso
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) := by
    rw [GeometricallyConnected.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  have : GeometricallyConnected P.designation.toBase := by
    rw [← he]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) e.inv
      (toBase K M.toBase)).mpr inferInstance
  have : ConnectedSpace P.designation.P :=
    GeometricallyConnected.connectedSpace P.designation.toBase P.designation.toBase.isOpenMap
  let G := RepresentsRelSubPic.relativeGroupLaw
    (P := algEquivZeroGroupCut M.toBase ε) P.representation
  let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
    (P := algEquivZeroGroupCut M.toBase ε) P.representation
  obtain ⟨eT, heT⟩ := JacobianVarieties.Kummer.exists_abelJacobi_fullTate_equiv
    M ε P.designation P.representation P.map P.pointClass Ω xi
  let eπ := G.fundamentalGroupEquivFullTateAt hc (xi ≫ P.map.val)
  have hP : Function.Surjective (fundamentalGroupHom P.map.val xi) := by
    intro δ
    obtain ⟨γ, hγ⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(xi)
      (eT.symm (eπ δ))
    refine ⟨γ, eπ.injective ?_⟩
    exact (heT γ).symm.trans
      ((congrArg eT hγ).trans (eT.apply_symm_apply (eπ δ)))
  let aj := abelJacobi M.toBase ε
  have hpoint : (xi ≫ aj.val) ≫ e.hom = xi ≫ P.map.val := by
    rw [Category.assoc, abelJacobi_comp_comparison]
  let ep : π₁ᵉᵗ(xi ≫ aj.val) →ₜ* π₁ᵉᵗ(xi ≫ P.map.val) :=
    pointedFundamentalGroupHom e.hom (xi ≫ aj.val) (xi ≫ P.map.val) hpoint
  have : (FiniteEtale.pullback e.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  have hep : Function.Bijective ep := pointedFundamentalGroupHom_bijective e.hom
    (xi ≫ aj.val) (xi ≫ P.map.val) hpoint
    (fundamentalGroupHom_bijective_of_pullback_isEquivalence e.hom (xi ≫ aj.val))
  have hcomp : ep.comp (fundamentalGroupHom aj.val xi) = fundamentalGroupHom P.map.val xi := by
    apply ContinuousMonoidHom.ext
    intro a
    change pointedFundamentalGroupHom e.hom (xi ≫ aj.val) (xi ≫ P.map.val) hpoint
      (fundamentalGroupHom aj.val xi a) = fundamentalGroupHom P.map.val xi a
    rw [pointedFundamentalGroupHom_apply]
    exact fundamentalGroupHom_comp_of_eq aj.val e.hom P.map.val
      (abelJacobi_comp_comparison M.toBase ε).symm xi hpoint a
  intro δ
  obtain ⟨γ, hγ⟩ := hP (ep δ)
  refine ⟨γ, hep.1 ?_⟩
  exact (DFunLike.congr_fun hcomp γ).trans hγ

end JacobianVarieties.Picard.Unpointed
