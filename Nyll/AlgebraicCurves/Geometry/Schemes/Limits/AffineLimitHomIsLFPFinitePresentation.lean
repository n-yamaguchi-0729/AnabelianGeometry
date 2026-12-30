/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimit
public import Nyll.SchemeTheory.Descent.FGSubalgebra

public import StacksFrontier.AlgebraicGeometry.Limits.LimitPreservingFunctorOfPoints

/-!
# Testing limit preservation on finitely generated subalgebras

View the spectra of the stages as a diagram in the slice. For any limit
preserving presheaf the colimit description gives both existence and detection
of equality. Stacks 05LX applies this observation to the functor of points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.AffineLimit

section

open FGSubalgebra

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

private noncomputable def models : (FGSubalgebra R A)ᵒᵖ ⥤ Over (Spec (CommRingCat.of R)) where
  obj i := Over.mk ((FGSubalgebra.specOver R A).app i)
  map h := Over.homMk ((specDiagram R A).map h)
    (((FGSubalgebra.specOver R A).naturality h).trans (Category.comp_id _))
  map_id i := by
    apply Over.OverMorphism.ext
    exact (specDiagram R A).map_id i
  map_comp g h := by
    apply Over.OverMorphism.ext
    exact (specDiagram R A).map_comp g h

private noncomputable def systemCone : Cone (models R A) where
  pt := AlgebraicGeometry.specOver R A
  π :=
    { app i := Over.homMk ((specCone R A).π.app i)
        (NatTrans.congr_app (specCone_π_comp_specOver R A) i)
      naturality i j h := by
        apply Over.OverMorphism.ext
        exact (specCone R A).π.naturality h }

private theorem colimitOfModels (F : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type v)
    (hF : Scheme.IsLimitPreserving _ F) :
    Nonempty (IsColimit (F.mapCocone (systemCone R A).op)) := by
  let := IsCofiltered.isConnected (C := (FGSubalgebra R A)ᵒᵖ)
  have limit : IsLimit (systemCone R A) :=
    isLimitOfReflects (Over.forget (Spec (CommRingCat.of R)))
      (nonempty_isLimit_specCone R A).some
  exact (hF _ (models R A) (fun i =>
    inferInstanceAs (IsAffine ((specDiagram R A).obj i)))).preserves limit.op

end

theorem finiteStageDescent {R : Type u} [CommRing R]
    (F : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type v) (hF : Scheme.IsLimitPreserving _ F) :
    IsLFPSurj F ∧ IsLFPInj F := by
  constructor
  · intro A _ _ x
    obtain ⟨col⟩ := colimitOfModels R A F hF
    obtain ⟨i, y, e⟩ := Types.jointly_surjective_of_isColimit col x
    exact ⟨i.unop.unop.val, i.unop.unop.property, y, e⟩
  · intro A _ _ B fg x y eq
    obtain ⟨col⟩ := colimitOfModels R A F hF
    let i : FGSubalgebra R A := ⟨B, fg⟩
    obtain ⟨j, f, e⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff' col (i := op (op i)) x y).mp eq
    exact ⟨j.unop.unop.val, j.unop.unop.property, f.unop.unop.le, e⟩

theorem homIsLFP_of_locallyOfFinitePresentation (R : Type u) [CommRing R]
    {X : Scheme.{u}} (ξ : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation ξ] :
    HomIsLFP ξ := by
  obtain ⟨cover, detect⟩ := finiteStageDescent (yoneda.obj (Over.mk ξ))
    ((Scheme.locallyOfFinitePresentation_iff_isLimitPreserving_yoneda ξ).mp inferInstance)
  constructor
  · intro A _ _ g hg
    let a : specOver R A ⟶ Over.mk ξ := Over.homMk g hg
    obtain ⟨B, fg, k, e⟩ := cover A a
    change specOver R B ⟶ Over.mk ξ at k
    exact ⟨B, fg, k.left, Over.w k, congrArg (fun a : specOver R A ⟶ Over.mk ξ => a.left) e⟩
  · intro A _ _ B fg g k hg hk eq
    let a : specOver R B ⟶ Over.mk ξ := Over.homMk g hg
    let b : specOver R B ⟶ Over.mk ξ := Over.homMk k hk
    obtain ⟨C, fin, le, e⟩ := detect A B fg a b
      (by apply Over.OverMorphism.ext; exact eq)
    exact ⟨C, fin, le, congrArg (fun a : specOver R C ⟶ Over.mk ξ => a.left) e⟩

end AlgebraicGeometry.AffineLimit

open _root_.AlgebraicGeometry.FGSubalgebra in
attribute [-instance]
  AlgebraicGeometry.FGSubalgebra.instIsDirectedLe
  instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram
  AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite
  AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram
  AlgebraicGeometry.FGSubalgebra.instNonempty
  AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraValFG
  instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram
  AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraValFG
  AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram
  AlgebraicGeometry.FGSubalgebra.instIsFiltered
attribute [-simp] AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply
