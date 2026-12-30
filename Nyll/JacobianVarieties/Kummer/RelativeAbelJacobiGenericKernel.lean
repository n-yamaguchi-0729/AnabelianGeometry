/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationFunctor
public import Nyll.JacobianVarieties.Kummer.AbelJacobiPrimePowerKernel
public import Nyll.JacobianVarieties.Picard.GroupLaw.RelativeGroupLawBaseChangeEq
public import Nyll.JacobianVarieties.Picard.AbelJacobi.AbelJacobiPointClassRingBaseChange

/-! # The prime-power kernel of the original relative Abel–Jacobi map -/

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

/-- The original relative Abel–Jacobi map on the geometric generic fibre
induces the actual maximal abelian pro-p kernel in Tate monodromy. -/
theorem relative_abelJacobi_generic_primePowerMonodromy_ker_eq
    {R K : Type u} [CommRing R] [Field K] [CharZero K] [IsAlgClosed K] [Algebra R K]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
    (D : RelativePic0Designation R c)
    (hD : RepresentsRelSubPic c mark (algEquivZeroCut c mark) D)
    [Smooth D.toBase] [IsProper D.toBase] [GeometricallyConnected D.toBase]
    (aj : SchemeHomOver c D.toBase)
    (hclass : ∀ (L : Type u) [Field L] (t : Spec (.of L) ⟶ Spec (.of R))
      (x : SchemeHomOver t c),
      Nonempty ((hD.poincare.pullbackAlong
        ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
          ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (t ≫ mark.val)
            ((Category.assoc _ _ _).trans
              ((congrArg (t ≫ ·) mark.property).trans (Category.comp_id t)))).idealModule))
    (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback c (Spec.algebraMap R K)) :
    let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c mark) hD
    let hc : G.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative
      (P := algEquivZeroGroupCut c mark) hD
    let : IsProper (RelativeGroupLaw.baseChangeStr (Spec.algebraMap R K) D.toBase) :=
      inferInstanceAs (IsProper (pullback.snd D.toBase (Spec.algebraMap R K)))
    let : Smooth (RelativeGroupLaw.baseChangeStr (Spec.algebraMap R K) D.toBase) :=
      inferInstanceAs (Smooth (pullback.snd D.toBase (Spec.algebraMap R K)))
    let Gη := G.baseChange (Spec.algebraMap R K)
    let hcη : Gη.IsCommutative :=
      RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap R K) (G := G) hc
    let ajη := properFamilyFiberMap c D.toBase aj.val aj.property (Spec.algebraMap R K)
    ∀ β : fiber (x ≫ ajη) ≅ fiber (Gη.one (𝟙 (Spec (.of K)))).val,
      ((toPrimePowerTateHom p Gη hcη).comp
        ((ContinuousMonoidHom.ofClass (continuousConjAut β)).comp
          (fundamentalGroupHom ajη x))).toMonoidHom.ker =
        AbelianProPQuotient.kernel p (π₁ᵉᵗ(x)) := by
  intro G hc properη smoothη Gη hcη ajη β
  let e := Spec.algebraMap R K
  let cK : pullback c e ⟶ Spec (.of K) := pullback.snd c e
  let : IsProper cK := inferInstanceAs (IsProper (pullback.snd c e))
  let : SmoothOfRelativeDimension 1 cK :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c e))
  let : Smooth cK := SmoothOfRelativeDimension.smooth 1 cK
  let : GeometricallyConnected cK := inferInstanceAs (GeometricallyConnected (pullback.snd c e))
  let : GeometricallyIntegral cK := Smooth.geometricallyIntegral_of_geometricallyConnected cK
  let : IsIntegral (pullback c e) := GeometricallyIntegral.isIntegral_of_subsingleton cK
  let : Algebra K (pullback c e).functionField := (baseToFunctionField cK).toAlgebra
  let : IsCurveOver K (pullback c e).functionField :=
    (literalCurveModel_functionField_properties cK).1
  let M := literalCurveModel cK
  let : GeometricallyIntegral M.toBase := inferInstanceAs (GeometricallyIntegral cK)
  let DK : RelativePic0Designation K M.toBase := D.baseChange K
  let : Smooth DK.toBase := inferInstanceAs (Smooth (pullback.snd D.toBase e))
  let : IsProper DK.toBase := inferInstanceAs (IsProper (pullback.snd D.toBase e))
  let : GeometricallyConnected DK.toBase :=
    inferInstanceAs (GeometricallyConnected (pullback.snd D.toBase e))
  obtain ⟨hDK, hPK⟩ := exists_representsRelSubPic_baseChange R c mark D hD K
  have hcls := abelJacobi_point_class_baseChange_of_commRing R c mark D hD aj hclass K hDK hPK
  let ajK : SchemeHomOver cK DK.toBase :=
    ⟨properFamilyFiberMap c D.toBase aj.val aj.property e,
      properFamilyFiberMap_snd c D.toBase aj.val aj.property e⟩
  let markK : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase := sectionBaseChange K mark
  let repK : RepresentsRelSubPic M.toBase markK (algEquivZeroCut M.toBase markK) DK := hDK
  let GK := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase markK) repK
  have hG : GK = Gη := relativeGroupLaw_baseChange_eq R c mark D hD K hDK hPK
  let P (B : RelativeGroupLaw K DK.toBase) : Prop :=
    ∀ (hb : B.IsCommutative) (r : fiber (x ≫ ajK.val) ≅ fiber (B.one (𝟙 (Spec (.of K)))).val),
      ((toPrimePowerTateHom p B hb).comp
        ((ContinuousMonoidHom.ofClass (continuousConjAut r)).comp
          (fundamentalGroupHom ajK.val x))).toMonoidHom.ker =
        AbelianProPQuotient.kernel p (π₁ᵉᵗ(x))
  have hK : P GK := by
    intro hb r
    exact abelJacobi_primePowerMonodromy_ker_eq M markK DK repK ajK hcls p x r
  have hη : P Gη := hG ▸ hK
  exact hη hcη β

end JacobianVarieties.Kummer
