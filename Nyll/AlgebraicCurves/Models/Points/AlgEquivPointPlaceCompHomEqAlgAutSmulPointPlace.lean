/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear

import Nyll.SchemeTheory.FunctionFields.SemilinearCoefficients
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
import Nyll.AlgebraicCurves.Models.Points.PointPlaceCompEqCongrRingEquiv

/-! # Transport along the generic square of a curve isomorphism -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u v

noncomputable section

namespace AlgebraicCurve.CurveModel.FunctionFieldPull

variable {X Y Z : Scheme.{u}}

section
variable [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z]

/-- Extend a germ from the target generic point before pulling back on stalks. -/
def pull (f : X ⟶ Y) (h : f.base (genericPoint X) ⤳ genericPoint Y) :
    Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes h ≫ f.stalkMap (genericPoint X)

theorem genericSquare (f : X ⟶ Y) (h : f.base (genericPoint X) ⤳ genericPoint Y) :
    Spec.map (pull f h) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  rw [pull, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem pull_germ (f : X ⟶ Y) (h : f.base (genericPoint X) ⤳ genericPoint Y)
    (U : Y.Opens) (hU : genericPoint Y ∈ U) (s : Γ(Y, U)) :
    pull f h (Y.presheaf.germ U (genericPoint Y) hU s) =
      X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (h.mem_open U.isOpen hU) (f.app U s) := by
  refine Eq.trans ?_ (f.germ_stalkMap_apply U (genericPoint X) (h.mem_open U.isOpen hU) s)
  rw [pull, CommRingCat.comp_apply]
  apply congrArg (fun t => f.stalkMap (genericPoint X) t)
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

theorem pull_algebraMap (f : X ⟶ Y) (h : f.base (genericPoint X) ⤳ genericPoint Y) (x : X)
    (a : Y.presheaf.stalk (f.base x)) :
    pull f h (algebraMap (Y.presheaf.stalk (f.base x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  obtain ⟨U, hx, t, rfl⟩ := Y.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨f x, hx⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  erw [Y.algebraMap_germ_eq_germToFunctionField hx, Scheme.Hom.germ_stalkMap_apply,
    X.algebraMap_germ_eq_germToFunctionField]
  exact pull_germ f h U ((genericPoint_specializes (f x)).mem_open U.isOpen hx) t

theorem pull_id : pull (𝟙 X) (specializes_refl _) = 𝟙 _ := by
  apply Spec.map_injective
  apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
  erw [genericSquare, Spec.map_id, Category.comp_id]

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f.base (genericPoint X) ⤳ genericPoint Y)
    (hg : g.base (genericPoint Y) ⤳ genericPoint Z) :
    pull (f ≫ g) ((g.base.hom.map_specializes hf).trans hg) = pull g hg ≫ pull f hf := by
  apply Spec.map_injective
  apply (cancel_mono (Z.fromSpecStalk (genericPoint Z))).mp
  refine (genericSquare (f ≫ g) _).trans ?_
  rw [Spec.map_comp, Category.assoc (Spec.map _)]
  erw [genericSquare g hg, ← Category.assoc (Spec.map _), genericSquare f hf, Category.assoc]

end

variable [IsIntegral X] [IsIntegral Y]

theorem specializes_of_iso (e : X ≅ Y) : e.hom.base (genericPoint X) ⤳ genericPoint Y :=
  specializes_of_eq (genericPoint_eq_of_isOpenImmersion e.hom)

theorem inversePair (e : X ≅ Y) :
    (pull e.hom (specializes_of_iso e)).hom.comp
      (pull e.inv (specializes_of_iso e.symm)).hom = RingHom.id _ := by
  have h : pull e.inv (specializes_of_iso e.symm) ≫ pull e.hom (specializes_of_iso e) =
      𝟙 _ := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    rw [Spec.map_comp, Category.assoc, genericSquare, ← Category.assoc,
      genericSquare, Category.assoc, Iso.hom_inv_id, Category.comp_id, Spec.map_id,
        Category.id_comp]
  exact congrArg CommRingCat.Hom.hom h

/-- The induced isomorphism of function fields. -/
def equivOfIso (e : X ≅ Y) : Y.functionField ≃+* X.functionField :=
  RingEquiv.ofRingHom (pull e.hom (specializes_of_iso e)).hom
    (pull e.inv (specializes_of_iso e.symm)).hom (inversePair e) (inversePair e.symm)

theorem equivOfIso_apply (e : X ≅ Y) (a : Y.functionField) :
    equivOfIso e a = pull e.hom (specializes_of_iso e) a := rfl

theorem pull_baseToFunctionField {K : Type u} [Field K] (f : X ⟶ Y)
    (h : f.base (genericPoint X) ⤳ genericPoint Y)
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K)) (hf : f ≫ cY = cX)
    (a : K) :
    pull f h (baseToFunctionField cY a) = baseToFunctionField cX a := by
  have d : DenseRange f :=
    f.denseRange_iff_map_genericPoint_eq.mpr (h.antisymm (genericPoint_specializes _)).eq
  have : IsDominant f := ⟨d⟩
  have eq := functionFieldMap_comp_baseToFunctionField cY f d
  rw [hf] at eq
  exact DFunLike.congr_fun eq a

end AlgebraicCurve.CurveModel.FunctionFieldPull

namespace AlgebraicCurve.CurveModel
open AlgebraicCurve.CurveModel.FunctionFieldPull

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-- Pullback in the chosen field coordinates of two models. -/
def fieldPullbackIso (M N : CurveModel K L) (e : M.C ≅ N.C) : L ≃+* L :=
  N.ffEquiv.trans ((equivOfIso e).trans M.ffEquiv.symm)

theorem fieldPullbackSquare (M N : CurveModel K L) (e : M.C ≅ N.C) :
    M.C.fromSpecStalk (genericPoint M.C) ≫ e.hom =
      Spec.map (CommRingCat.ofHom (M.ffEquiv.toRingHom.comp
        ((M.fieldPullbackIso N e).toRingHom.comp N.ffEquiv.symm.toRingHom))) ≫
          N.C.fromSpecStalk (genericPoint N.C) := by
  rw [← genericSquare e.hom (specializes_of_iso e)]
  apply congrArg (· ≫ N.C.fromSpecStalk (genericPoint N.C))
  apply congrArg Spec.map
  ext z
  change equivOfIso e z =
    M.ffEquiv (M.ffEquiv.symm (equivOfIso e (N.ffEquiv (N.ffEquiv.symm z))))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

end AlgebraicCurve.CurveModel

namespace AlgebraicCurve
open AlgebraicCurve.CurveModel.FunctionFieldPull

theorem CurveModel.exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
    (K : Type u) [Field K] [IsAlgClosed K] (L : Type v) [Field L] [Algebra K L]
    (M M' : AlgebraicCurve.CurveModel K L) (e : M.C ≅ M'.C) (he : e.hom ≫ M'.toBase = M.toBase) :
    ∃ τ : L ≃ₐ[K] L,
      ∀ x : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _},
        M'.pointEquivPlace ⟨x.val ≫ e.hom, by rw [Category.assoc, he]; exact x.property⟩ =
          SemilinearAut.ofAlgAut τ • M.pointEquivPlace x := by
  let a := M.fieldPullbackIso M' e
  have base (b : K) : a (algebraMap K L b) = algebraMap K L b := by
    apply M.ffEquiv.injective
    change M.ffEquiv (M.ffEquiv.symm (equivOfIso e (M'.ffEquiv (algebraMap K L b)))) = _
    rw [RingEquiv.apply_symm_apply, M'.ffEquiv_algebraMap, M.ffEquiv_algebraMap]
    exact pull_baseToFunctionField e.hom (specializes_of_iso e) _ _ he b
  let τ : L ≃ₐ[K] L := (AlgEquiv.ofCommutes (e := a) base).symm
  refine ⟨τ, fun x => ?_⟩
  refine M.imagePlaceOfSquare M' e.hom a.toRingHom (M.fieldPullbackSquare M' e) x
    ⟨x.val ≫ e.hom, by rw [Category.assoc, he]; exact x.property⟩
    (Scheme.Hom.comp_apply x.val e.hom _) _ ?_
  intro b hb
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    SemilinearAut.inv_smul_def]
  exact hb

end AlgebraicCurve
