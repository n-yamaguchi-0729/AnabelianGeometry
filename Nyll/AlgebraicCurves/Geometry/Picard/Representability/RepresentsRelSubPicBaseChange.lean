/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.RepresentableByRepresentableByRestrictFiniteEtale

/-! # Effective descent of pointed Picard representations -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve GoodReductionJacobian

namespace BaseChange

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) (B : Type u) [CommRing B] [Algebra R B]
  {D : RelativePic0Designation B (baseChange R c B)}
  (h : RepresentsRelSubPic (baseChange R c B) (sectionBaseChange B ε)
    (algEquivZeroCut (baseChange R c B) (sectionBaseChange B ε)) D)

/-- Represent the restricted Picard functor via the base change comparison. -/
def representableByRestrict :
    ((Over.map (specMap R B)).op ⋙ relSubPicPresheaf c ε (algEquivZeroCut c ε)).RepresentableBy
      (Over.mk D.toBase) :=
  Functor.RepresentableBy.ofIso h.representableBy (relSubPicPresheafAlgEquivZeroCutIso c ε B)

/-- The given action descends a family of classes. The origin of the
descended object is forced by the class of the unit bundle. -/
theorem descendPointed [Module.Finite R B] [Algebra.Etale R B] [Module.FaithfullyFlat R B]
    (sheaf : ∀ T : Over (Spec (.of R)),
      Presieve.IsSheafFor (relSubPicPresheaf c ε (algEquivZeroCut c ε))
        (Presieve.singleton ((Over.mapPullbackAdj (specMap R B)).counit.app T)))
    (effective : (DescentAction.ofRepresentableBy (specMap R B)
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)) D.toBase
        (representableByRestrict c ε B h)).Effective) :
    ∃ (E : RelativePic0Designation R c)
      (_ : RepresentsRelSubPic c ε (algEquivZeroCut c ε) E)
      (i : pullback E.toBase (specMap R B) ≅ D.P),
        i.hom ≫ D.toBase = pullback.snd E.toBase (specMap R B) := by
  obtain ⟨flat, surj⟩ := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R B))).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr
      inferInstance)
  obtain ⟨Y, p, e, i, square⟩ := representableBy_of_effective_action
    (Spec.map (CommRingCat.ofHom (algebraMap R B))) _ sheaf D.toBase
      (representableByRestrict c ε B h) effective
  exact ⟨designationOfRepresentableBy e, pointedWitness e, i, square⟩

end BaseChange

end AlgebraicGeometry.RelPicard

end
