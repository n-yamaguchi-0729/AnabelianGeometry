/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusIso

/-! # Geometric genus over an algebraically closed base -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SmoothProperCurve

universe u

/-- Over an algebraically closed base the geometric genus is the genus of
the actual original function field. -/
theorem geometricGenus_eq_nativeFunctionField
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] :
    let _ : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    geometricGenus k c = genusFF k C.functionField := by
  intro alg
  let b := specMap k k
  let Z := pullback c b
  let d := pullback.snd c b
  have hb : b = 𝟙 (Spec (.of k)) := by
    change Spec.map (𝟙 (CommRingCat.of k)) = _
    exact Spec.map_id (CommRingCat.of k)
  let _ : IsIso b := hb.symm ▸ (inferInstance : IsIso (𝟙 (Spec (.of k))))
  let _ : IsIntegral Z := isIntegral_pullback_Spec_field b
  let _ : Algebra k (Z : Scheme).functionField := (baseToFunctionField d).toAlgebra
  let e : Z ≅ C := asIso (pullback.fst c b)
  have hh : e.hom ≫ c = d :=
    pullback.condition.trans ((congrArg (fun f => d ≫ f) hb).trans (Category.comp_id d))
  obtain ⟨f⟩ := nonempty_algEquiv_functionField_of_iso d c e hh
  exact (geometricGenus_eq_genusFF_baseChange k c k).trans (genusFF_eq_of_algEquiv f)

end AlgebraicGeometry.SmoothProperCurve
