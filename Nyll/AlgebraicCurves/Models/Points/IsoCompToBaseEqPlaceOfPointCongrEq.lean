/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.Pic0Congr
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.OpenImmersionFunctionFieldIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.IsoCompEqOpenImmersion
public import Nyll.AlgebraicCurves.Models.FunctionFields.FiniteFlatHomAlgHom
import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

/-! # Isomorphisms of models by finite birational descent -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace AlgebraicCurve.CurveModel

theorem isoOfFieldEquiv {K : Type u} [Field K]
    {F : Type v} [Field F] [Algebra K F] {E : Type w} [Field E] [Algebra K E]
    (X : CurveModel K F) (Y : CurveModel K E) (φ : F ≃ₐ[K] E)
    (hi : φ.toAlgHom.toRingHom.IsIntegral) :
    ∃ e : Y.C ≅ X.C, e.hom ≫ X.toBase = Y.toBase ∧
      Y.C.fromSpecStalk (genericPoint Y.C) ≫ e.hom =
        Spec.map (CommRingCat.ofHom
          (Y.ffEquiv.toRingHom.comp (φ.toAlgHom.toRingHom.comp X.ffEquiv.symm.toRingHom))) ≫
          X.C.fromSpecStalk (genericPoint X.C) ∧
      ∀ y : closedPoints Y.C, ∃ h : e.hom y.val ∈ closedPoints X.C,
        X.placeOfPoint ⟨e.hom y.val, h⟩ = (Y.placeOfPoint y).restrictAlong φ.toAlgHom hi := by
  have hf : FiniteAlong K φ.toAlgHom :=
    RingHom.Finite.of_surjective φ.toAlgHom.toRingHom φ.surjective
  obtain ⟨f, base, fin, _, _, _, square, image, _⟩ :=
    exists_finite_flat_hom_of_algHom X Y φ.toAlgHom hi hf
  let θ := X.ffEquiv.symm.trans (φ.toRingEquiv.trans Y.ffEquiv)
  obtain ⟨dense, pull⟩ := canonicalOfSquare f θ.toRingHom square
  have : IsDominant f := (isDominant_iff f).mpr dense
  have : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : IsIso (f.stalkMap (genericPoint Y.C)) := by
    have iso : IsIso (CommRingCat.ofHom (f.denseFieldMap dense)) := by
      rw [pull]
      exact inferInstanceAs (IsIso θ.toCommRingCatIso.hom)
    let i : X.C.presheaf.stalk (genericPoint X.C) ⟶
        X.C.presheaf.stalk (f (genericPoint Y.C)) :=
      (X.C.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom
    have : IsIso i := by unfold i; infer_instance
    exact (isIso_comp_left_iff i (f.stalkMap (genericPoint Y.C))).mp iso
  have : Smooth X.toBase := SmoothOfRelativeDimension.smooth 1 X.toBase
  have : IsNormalIntegral X.C := Smooth.isNormalIntegral_of_isIntegral X.toBase
  have : IsNormal X.C := IsNormalIntegral.isNormal X.C
  have : IsIso f := isIso_of_isIntegralHom_of_isBirational_of_isNormal f
    (isBirational_of_isIso_stalkMap_genericPoint f)
  exact ⟨asIso f, base, square, image⟩

theorem exists_iso_comp_toBase_eq_placeOfPoint_congr_eq
    {K : Type u} [Field K]
    {F : Type v} [Field F] [Algebra K F] {F' : Type w} [Field F'] [Algebra K F']
    (φ : F ≃ₐ[K] F') (M : CurveModel K F) (M' : CurveModel K F') :
    ∃ (e : M.C ≅ M'.C) (_ : e.hom ≫ M'.toBase = M.toBase),
      ∀ x : closedPoints M.C,
        M'.placeOfPoint ⟨e.hom.base x.val, by
            change IsClosed ({e.hom.base x.val} : Set M'.C)
            rw [← Set.image_singleton]
            exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isClosedMap _ x.property⟩
          = Place.congrRingEquiv φ.toRingEquiv (fun a => φ.commutes a) (M.placeOfPoint x) := by
  obtain ⟨e, base, _, image⟩ := isoOfFieldEquiv M' M φ.symm
    (RingHom.isIntegral_of_surjective _ φ.symm.surjective)
  refine ⟨e, base, fun x => ?_⟩
  exact (image x).choose_spec

end AlgebraicCurve.CurveModel
