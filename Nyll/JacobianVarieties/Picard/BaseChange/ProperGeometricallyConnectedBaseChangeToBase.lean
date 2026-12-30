/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.PicardRepresentabilityBaseChange

/-! # Properness and geometric connectedness for the base changed family -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

/-- A change of representing object is cartesian over the identity on the base. -/
theorem RepresentsRelSubPic.transfer {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c} {P : SubPicCondition c ε}
    {D D' : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P D) (h' : RepresentsRelSubPic c ε P D')
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange] (q : Q D'.toBase) :
    Q D.toBase := by
  let i := h.witness.uniqueUpToIso h'.witness
  let e : D.P ≅ D'.P := (Over.forget _).mapIso i
  have overBase : e.hom ≫ D'.toBase = D.toBase := Over.w i.hom
  have sq : IsPullback e.hom D.toBase D'.toBase (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨overBase.trans (Category.comp_id _).symm⟩
  exact MorphismProperty.of_isPullback (P := Q) sq q

/-- Smoothness, properness and connected geometric fibres are independent of the
choice of the scheme representing the pointed functor over a field. -/
theorem RepresentsRelSubPic.fieldGeometry {K : Type u} [Field K] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of K)} [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] {ε : SchemeHomOver (𝟙 _) c} {D : RelativePic0Designation K c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) :
    Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  obtain ⟨D', ⟨r⟩, smooth, proper, connected⟩ := exists_representsRelSubPic_of_field K c ε
  have : MorphismProperty.IsStableUnderBaseChange
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) :=
    GeometricallyConnected.eq_geometrically ▸ inferInstance
  exact ⟨h.transfer r @Smooth smooth, h.transfer r @IsProper proper,
    h.transfer r @GeometricallyConnected connected⟩

theorem isProper_and_geometricallyConnected_baseChange_toBase_of_representsRelSubPic_of_field
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [LocallyOfFiniteType D.toBase]
    (K : Type u) [Field K] [Algebra R K]
    [IsProper (baseChange R c K)] [SmoothOfRelativeDimension 1 (baseChange R c K)]
    [GeometricallyIntegral (baseChange R c K)] :
    IsProper (D.baseChange K).toBase ∧ GeometricallyConnected (D.baseChange K).toBase :=
  (exists_representsRelSubPic_baseChange R c ε D h K).elim fun r _ => r.fieldGeometry.2

end AlgebraicGeometry.RelPicard
