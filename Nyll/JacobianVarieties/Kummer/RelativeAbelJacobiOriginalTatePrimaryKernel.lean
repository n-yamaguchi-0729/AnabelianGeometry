/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.JacobianVarieties.Kummer.RelativeAbelJacobiGenericKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OriginalGenericTateKernel
public import Nyll.JacobianVarieties.Kummer.AbelJacobiPrimePowerKernel
public import Nyll.JacobianVarieties.Picard.GroupLaw.RelativeGroupLawBaseChangeEq
public import Nyll.JacobianVarieties.Picard.AbelJacobi.AbelJacobiPointClassRingBaseChange

/-! # The native Tate coordinates detect the actual proper primary class -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.PreGaloisCategory
open GoodReductionJacobian NeronModelInfra ProCGroups ProCGroups.Abelian
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

namespace JacobianVarieties.Kummer

/-- If the original Tate coordinates of the Abel–Jacobi image are trivial,
the original proper primary class is trivial. -/
theorem relative_abelJacobi_originalPrimePowerTate_eq_one_imp_class_eq_one
    {R K : Type} [CommRing R] [Field K] [CharZero K] [IsAlgClosed K] [Algebra R K]
    {C : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
    (D : RelativePic0Designation R c)
    (hD : RepresentsRelSubPic c mark (algEquivZeroCut c mark) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (aj : SchemeHomOver c D.toBase)
    (hclass : ∀ (L : Type) [Field L] (t : Spec (.of L) ⟶ Spec (.of R))
      (x : SchemeHomOver t c),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (t ≫ mark.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) mark.property).trans (Category.comp_id t)))).idealModule))
    (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback c (Spec.algebraMap R K)) :
    let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c mark) hD
    let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
      (P := algEquivZeroGroupCut c mark) hD
    let Gη := G.baseChange (Spec.algebraMap R K)
    let ajη := properFamilyFiberMap c D.toBase aj.val aj.property (Spec.algebraMap R K)
    ∀ (β : fiber (x ≫ ajη) ≅ fiber (Gη.one (𝟙 (Spec (.of K)))).val) (g : π₁ᵉᵗ(x)),
      originalPrimePowerTateHom G hc p (β.conjAut (fundamentalGroupHom ajη x g)) = 1 →
      AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g = 1 := by
  intro G hc Gη ajη β g hg
  have hb := (originalPrimePowerTateHom_eq_one_iff_generic G hc p _).mp hg
  have h := relative_abelJacobi_generic_primePowerMonodromy_ker_eq c mark D hD aj hclass p x β
  have hg' : g ∈ AbelianProPQuotient.kernel p (π₁ᵉᵗ(x)) := by
    rw [← h]
    exact hb
  exact hg'

end JacobianVarieties.Kummer
