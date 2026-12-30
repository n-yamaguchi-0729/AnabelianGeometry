/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Models.FunctionFields.HomAlgHom

/-! # Restricting places via the image of a rational point -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

theorem pointRestriction {K : Type u} {F E : Type v} [Field K] [IsAlgClosed K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] (X : CurveModel K F) (Y : CurveModel K E)
    (φ : F →ₐ[K] E) (hi : φ.toRingHom.IsIntegral) (f : Y.C ⟶ X.C)
    (image : ∀ z : closedPoints Y.C, ∃ h : f z.val ∈ closedPoints X.C,
      X.placeOfPoint ⟨f z.val, h⟩ = (Y.placeOfPoint z).restrictAlong φ hi)
    (p : {q : Spec (.of K) ⟶ Y.C // q ≫ Y.toBase = 𝟙 _})
    (q : {q : Spec (.of K) ⟶ X.C // q ≫ X.toBase = 𝟙 _})
    (eq : p.val ≫ f = q.val) :
    (Y.pointEquivPlace p).restrictAlong φ hi = X.pointEquivPlace q := by
  obtain ⟨h, ih⟩ := image (pointEquivClosedPoint Y.toBase p)
  refine ih.symm.trans (congrArg X.placeOfPoint (Subtype.ext ?_))
  change f (pointEquivClosedPoint Y.toBase p).val = (pointEquivClosedPoint X.toBase q).val
  simpa only [pointEquivClosedPoint_apply_coe, ← eq] using
    (Scheme.Hom.comp_apply p.val f (IsLocalRing.closedPoint K)).symm

theorem exists_hom_pointEquivPlace_restrict_eq {K : Type u} [Field
  K] [IsAlgClosed K]
    [CharZero K] {F F' : Type u} [Field F] [Algebra K F] [Field F'] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [Module.Finite F F']
    (M : CurveModel K F) (M' : CurveModel K F') :
    ∃ π : M'.C ⟶ M.C,
      π ≫ M.toBase = M'.toBase ∧
      IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      (∀ x : M.C, π.finrank x = Module.finrank F F') ∧
      M'.C.fromSpecStalk (genericPoint M'.C) ≫ π =
        Spec.map (CommRingCat.ofHom
          (M'.ffEquiv.toRingHom.comp ((algebraMap F F').comp M.ffEquiv.symm.toRingHom))) ≫
          M.C.fromSpecStalk (genericPoint M.C) ∧
      (∀ (y : {q : Spec (CommRingCat.of K) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _})
          (x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
        y.val ≫ π = x.val → (M'.pointEquivPlace y).restrict F = M.pointEquivPlace x) ∧
      ∀ π' : M'.C ⟶ M.C,
        M'.C.fromSpecStalk (genericPoint M'.C) ≫ π' =
          M'.C.fromSpecStalk (genericPoint M'.C) ≫ π → π' = π := by
  let φ := IsScalarTower.toAlgHom K F F'
  have eq : algebraAlong φ = (inferInstance : Algebra F F') :=
    Algebra.algebra_ext _ _ fun _ => rfl
  have hf : FiniteAlong K φ :=
    (congrArg (fun a : Algebra F F' => let : Algebra F F' := a; Module.Finite F F') eq).mpr
      ‹Module.Finite F F'›
  have hi : φ.toRingHom.IsIntegral := fun z => Algebra.IsIntegral.isIntegral (R := F) z
  obtain ⟨f, hb, hf', hflat, hp, degree, square, image, unique⟩ :=
    exists_finite_flat_hom_of_algHom M M' φ hi hf
  refine ⟨f, hb, hf', hflat, hp, ?_, square, pointRestriction M M' φ hi f image, unique⟩
  intro x
  exact (degree x).trans
    (congrArg (fun a : Algebra F F' => let : Algebra F F' := a; Module.finrank F F') eq)

end AlgebraicCurve.CurveModel
