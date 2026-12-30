/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.ModulusAbelGroupScalarExtension

/-! # Jacobian point restriction on rigidified class representatives -/

public section

noncomputable section

universe u

open CategoryTheory Opposite NeronModelInfra
open AlgebraicGeometry.SmoothProperCurve
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

attribute [local instance] filteredCommGrpHasColimitsOfShape

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))

local notation "s" => specMap K L
local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity (specMap K L)
local notation "J" => Scheme.fppfTopology.over (Spec (CommRingCat.of K))
local notation "JL" => Scheme.fppfTopology.over (Spec (CommRingCat.of L))
local notation "P" => modulusPicardZeroGroupPresheaf c (modulusCurveMap D)
local notation "PL" => modulusPicardZeroGroupPresheaf cL (modulusCurveMap DL)

/-- The actual point comparison sends a represented rigidified class to the
same class on the composite parameter over the smaller field. -/
theorem groupScalarExtensionPointEquiv_raw
    (T : Over (Spec (.of L)))
    (z : modulusPicardZeroSubgroup cL (modulusCurveMap DL) T) :
    let V := (Over.map s).obj T
    groupScalarExtensionPointEquiv c D L T
        ((pointEquiv cL DL T).symm (((toSheafify JL PL).app (op T)).hom z)) =
      (pointEquiv c D V).symm
        (((toSheafify J P).app (op V)).hom
          (((modulusPicardZeroGroup_divisorScalarExtensionIso (c := c) D L).hom.app
            (op T)).hom z)) := by
  intro V
  let e := pointEquiv c D V
  let eL := pointEquiv cL DL T
  let σ := (((sheafToPresheaf JL CommGrpCat.{u + 1}).mapIso
    (modulusPicardZeroGroupSheaf_divisorScalarExtensionIso D L)).app
    (op T)).commGroupIsoToMulEquiv
  let a : (modulusPicardZeroGroupSheaf cL (modulusCurveMap DL)).obj.obj (op T) :=
    ((toSheafify JL PL).app (op T)).hom z
  change e.symm (σ (eL (eL.symm a))) = _
  refine (congrArg (fun x => e.symm (σ x)) (eL.apply_symm_apply a)).trans ?_
  exact congrArg (fun α => e.symm ((α.app (op T)).hom z))
    (toSheafify_modulusPicardZeroGroup_divisorScalarExtension (c := c) D L)

/-- On classes with a chosen raw representative, restricting a point in the
original group scheme is induced by restricting that representative. -/
theorem pointEquiv_of_raw_comp
    {T T' : Over (Spec (.of K))} (f : T' ⟶ T)
    (z : modulusPicardZeroSubgroup c (modulusCurveMap D) T) :
    f ≫ (pointEquiv c D T).symm (((toSheafify J P).app (op T)).hom z) =
      (pointEquiv c D T').symm
        (((toSheafify J P).app (op T')).hom (((P).map f.op).hom z)) := by
  let Q := (modulusPicardZeroGroupSheaf c (modulusCurveMap D)).obj
  let e := toSheafify J P
  let x : (P).obj (op T) := z
  let r := groupRepresentable c D
  have hT' (x : T' ⟶ (groupScheme c D).X) :
      pointEquiv c D T' x = r.homEquiv x := by cases d <;> rfl
  let a : Q.obj (op T) := (e.app (op T)).hom x
  let a' : Q.obj (op T') := (e.app (op T')).hom ((P).map f.op x)
  have hp : r.homEquiv ((pointEquiv c D T).symm a) = a := by
    cases d <;> exact Equiv.apply_symm_apply _ _
  apply (pointEquiv c D T').injective
  refine (hT' _).trans ((r.homEquiv_comp f _).trans ?_)
  calc
    _ = (Q.map f.op).hom a := congrArg ((Q.map f.op).hom) hp
    _ = a' := (ConcreteCategory.congr_hom (e.naturality f.op) x).symm
    _ = _ := ((pointEquiv c D T').apply_symm_apply a').symm

end AlgebraicGeometry.GeneralizedJacobian
