/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.FunctionFieldAutomorphisms
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

/-! # The generic field source of a curve-model automorphism -/

@[expose] public section

universe uGeom

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurves.Models.Proofs
open CurveModel_exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
open AlgebraicCurve.CurveModel.ModelIndepSol

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral

/-- Pullback by an actual model automorphism commutes with the same
specified generic field source. The field automorphism is the original
function-field pullback, with no separately supplied naturality premise. -/
theorem functionFieldAut_genericSource
    {K F : Type uGeom} [Field K] [Field F] [Algebra K F]
    (M : CurveModel K F) (θ : M.C ≅ M.C) :
    Spec.map (CommRingCat.ofHom (M.functionFieldAut θ).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
          M.C.fromSpecStalk (genericPoint M.C)) =
      (Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
        M.C.fromSpecStalk (genericPoint M.C)) ≫ θ.hom := by
  let p := FunctionFieldPull.pull θ.hom (FunctionFieldPull.specializes_of_iso θ)
  have hcoeff : (M.functionFieldAut θ).toRingHom.comp M.ffEquiv.symm.toRingHom =
      M.ffEquiv.symm.toRingHom.comp p.hom := by
    apply RingHom.ext
    intro z
    change M.ffEquiv.symm (FunctionFieldPull.equivOfIso θ
      (M.ffEquiv (M.ffEquiv.symm z))) = M.ffEquiv.symm (p z)
    rw [M.ffEquiv.apply_symm_apply]
    rfl
  have hspec : Spec.map (CommRingCat.ofHom (M.functionFieldAut θ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ Spec.map p := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : M.C.functionField →+* F =>
      Spec.map (CommRingCat.ofHom f)) hcoeff
  have hp : Spec.map p ≫ M.C.fromSpecStalk (genericPoint M.C) =
      M.C.fromSpecStalk (genericPoint M.C) ≫ θ.hom := by
    change Spec.map (FunctionFieldPull.pull θ.hom (FunctionFieldPull.specializes_of_iso θ)) ≫
      M.C.fromSpecStalk (genericPoint M.C) = _
    rw [FunctionFieldPull.pull, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  calc
    _ = (Spec.map (CommRingCat.ofHom (M.functionFieldAut θ).toRingHom) ≫
          Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom)) ≫
            M.C.fromSpecStalk (genericPoint M.C) := (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫ Spec.map p) ≫
          M.C.fromSpecStalk (genericPoint M.C) :=
      congrArg (fun f => f ≫ M.C.fromSpecStalk (genericPoint M.C)) hspec
    _ = Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
          (M.C.fromSpecStalk (genericPoint M.C) ≫ θ.hom) := by
      rw [Category.assoc, hp]
    _ = _ := (Category.assoc _ _ _).symm

end AlgebraicCurve.CurveModel
