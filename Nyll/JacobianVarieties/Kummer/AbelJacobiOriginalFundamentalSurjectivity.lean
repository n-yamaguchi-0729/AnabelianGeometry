/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.AbelJacobiTate

/-! # Surjectivity of the original Abel–Jacobi fundamental-group map -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.RelPicard
open AlgebraicCurve CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.PreGaloisCategory
open GoodReductionJacobian NeronModelInfra ProCGroups.Abelian

namespace JacobianVarieties.Kummer

/-- The Abel–Jacobi map of the represented Picard variety induces a
surjection on the original geometric fundamental groups. -/
theorem abelJacobi_pointClass_fundamentalGroupHom_surjective
    {K F : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) [GeometricallyIntegral M.toBase]
    (mark : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (D : RelativePic0Designation K M.toBase)
    (hD : RepresentsRelSubPic M.toBase mark (algEquivZeroCut M.toBase mark) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (aj : SchemeHomOver M.toBase D.toBase)
    (hclass : ∀ (L : Type u) [Field L] (t : Spec (.of L) ⟶ Spec (.of K))
      (x : SchemeHomOver t M.toBase),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint M.toBase x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint M.toBase (t ≫ mark.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) mark.property).trans (Category.comp_id t)))).idealModule))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ M.C) :
    Function.Surjective (fundamentalGroupHom aj.val basePoint) := by
  let G := RepresentsRelSubPic.relativeGroupLaw
    (P := algEquivZeroGroupCut M.toBase mark) hD
  let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
    (P := algEquivZeroGroupCut M.toBase mark) hD
  obtain ⟨eT, heT⟩ := exists_abelJacobi_fullTate_equiv M mark D hD aj hclass Ω basePoint
  let eπ := G.fundamentalGroupEquivFullTateAt hc (basePoint ≫ aj.val)
  intro δ
  obtain ⟨γ, hγ⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(basePoint) (eT.symm (eπ δ))
  refine ⟨γ, eπ.injective ?_⟩
  exact (heT γ).symm.trans ((congrArg eT hγ).trans (eT.apply_symm_apply (eπ δ)))

end JacobianVarieties.Kummer
