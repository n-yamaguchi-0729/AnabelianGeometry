/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.Pic0EquivPointsAbelJacobi
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.IsoFibrePullbackFibreModuleTensorSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-! # Nonzero fibre sections of the twisted Poincaré bundle -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicCurve
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve

/-- A section criterion valid in every chart passes through an isomorphism of curves. -/
private theorem sectionsCriterion {k : Type u} [Field k] {C Y : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) (y : Y ⟶ Spec (.of k)) (i : C ≅ Y) (baseEq : i.hom ≫ y = c)
    (L : Y.Modules) (M : C.Modules) (iso : (Scheme.Modules.pullback i.hom).obj L ≅ M)
    (charts : Nonempty Y.TwoAffineOpenCover) {P : Prop}
    (test : ∀ V : C.TwoAffineOpenCover, Nontrivial (V.sectionsOf c M).H0 ↔ P) :
    (∀ W : Y.TwoAffineOpenCover, Nontrivial (W.sectionsOf y L).H0) ↔ P := by
  have compare (W : Y.TwoAffineOpenCover) : Nontrivial (W.sectionsOf y L).H0 ↔ P := by
    obtain ⟨V, _, _, ⟨e⟩, _⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
      c y i baseEq W L M iso.symm
    refine Iff.trans ?_ (test V)
    constructor
    · intro h
      exact e.symm.injective.nontrivial
    · intro h
      exact e.injective.nontrivial
  obtain ⟨W⟩ := charts
  exact ⟨fun all => (compare W).mp (all W), fun h U => (compare U).mpr h⟩

theorem exists_pic0_equiv_points_nontrivial_H0_iff_ell_pos
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    {F : Type u} [Field F] [Algebra k F] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (M : CurveModel k F) (e : M.C ≅ C) (he : e.hom ≫ c = M.toBase)
    (ε' : {p : Spec (CommRingCat.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) (hε' : ε'.val ≫ e.hom =
      ε.val) :
    let _ : GrpObj (Over.mk J.toBase) :=
      (show RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J from h).grpObj
    ∃ pts : Pic0 k F ≃ (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase),
      (∀ a b : Pic0 k F, pts (a + b) = pts a * pts b) ∧
      ∀ (Dv : Divisor.degZero (K := k) (F := F)) (d : ℕ),
        (∀ 𝒲 : (pullback (pullback.snd c J.toBase) (pts (Pic0.mk Dv)).left).TwoAffineOpenCover,
            Nontrivial (𝒲.sectionsOf (fibreAt c J.toBase (pts (Pic0.mk Dv)).left)
              (fibreModule c J.toBase (pts (Pic0.mk Dv)).left
                (h.poincare.L ⊗ sectionTwist c ε J.toBase d))).H0) ↔
          0 < ell ((Dv : Divisor k F) + Finsupp.single (M.pointEquivPlace ε') (d : ℤ)) := by
  intro groupObject
  obtain ⟨points, add, _, test⟩ :=
    exists_pic0_equiv_points_abelJacobi_of_curveModel k c ε J h M e he ε' hε'
  refine ⟨points, add, ?_⟩
  intro D d
  let x : Spec (.of k) ⟶ J.carrier.left := (points (Pic0.mk D)).left
  let π := pullback.snd (pullback.snd c J.toBase) x
  have integral : IsIntegral (pullback (pullback.snd c J.toBase) x) :=
    GeometricallyIntegral.isIntegral_of_subsingleton π
  obtain ⟨i, baseEq, _, twists⟩ :=
    exists_iso_fibre_pullback_fibreModule_tensor_sectionTwist_iso c ε J.toBase x
      (Over.w (points (Pic0.mk D)))
  obtain ⟨iso⟩ := twists h.poincare.L d
  exact sectionsCriterion c (fibreAt c J.toBase x) i baseEq _ _ iso
    (exists_twoAffineOpenCover_of_field k π) (test D d)

end AlgebraicGeometry.RelPicard
