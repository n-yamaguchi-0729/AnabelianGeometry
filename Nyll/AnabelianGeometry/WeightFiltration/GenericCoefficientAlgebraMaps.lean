/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra

/-! # Coefficient embeddings of the geometric generic point -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The geometric generic point of the original coefficient pullback has
both literal coefficient embeddings into its function-field closure. -/
theorem genericExtensionMorphism_coefficient_algebraMaps
    {E K : Type u} [Field E] [Field K] [Algebra E K]
    {U : Scheme.{u}} (s : U ⟶ Spec (.of E))
    [IsIntegral (pullback (Spec.algebraMap E K) s)]
    (L : Type u) [Field L] [Algebra (pullback (Spec.algebraMap E K) s).functionField L] :
    let b := Spec.algebraMap E K
    let Y := pullback b s
    let d := pullback.fst b s
    let q := pullback.snd b s
    let _ : Algebra K Y.functionField := (baseToFunctionField d).toAlgebra
    let _ : Algebra K L :=
      ((algebraMap Y.functionField L).comp (algebraMap K Y.functionField)).toAlgebra
    let _ : Algebra E L := ((algebraMap K L).comp (algebraMap E K)).toAlgebra
    let x := Y.genericExtensionMorphism L
    x ≫ d = ξ K L ∧ (x ≫ q) ≫ s = ξ E L := by
  intro b Y d q algKY algKL algEL x
  have hk : x ≫ d = ξ K L := by
    change (Spec.algebraMap Y.functionField L ≫ Y.fromSpecStalk (genericPoint Y)) ≫ d = _
    rw [Category.assoc, fromSpecStalk_genericPoint_comp_base]
    change Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)) ≫
      Spec.map (CommRingCat.ofHom (baseToFunctionField d)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine ⟨hk, ?_⟩
  have hq : d ≫ b = q ≫ s := pullback.condition
  rw [Category.assoc, ← hq, ← Category.assoc, hk]
  change Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap E K)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

end AnabelianGeometry.WeightFiltration
