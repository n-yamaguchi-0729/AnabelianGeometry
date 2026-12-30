/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.StructureMorphismNaturality

/-! # Semilinear base maps on function fields -/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicCurve

universe uCoefficientMap

/-- The structural function-field embedding composes with the literal
spectrum map of any supplied coefficient homomorphism. -/
theorem baseToFunctionField_comp_specMap
    {k E : Type uCoefficientMap} [Field k] [Field E]
    {X : Scheme.{uCoefficientMap}} [IsIntegral X]
    (c : X ⟶ Spec (.of E)) (a : k →+* E) :
    baseToFunctionField (c ≫ Spec.map (CommRingCat.ofHom a)) =
      (baseToFunctionField c).comp a := by
  have h : CommRingCat.ofHom (baseToFunctionField (c ≫ Spec.map (CommRingCat.ofHom a))) =
      CommRingCat.ofHom ((baseToFunctionField c).comp a) := by
    apply Spec.map_injective
    rw [← fromSpecStalk_genericPoint_comp_base]
    change X.fromSpecStalk (genericPoint X) ≫ c ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom a ≫ CommRingCat.ofHom (baseToFunctionField c))
    rw [Spec.map_comp, ← fromSpecStalk_genericPoint_comp_base, Category.assoc]
  exact congrArg CommRingCat.Hom.hom h

/-- A semilinear scheme square gives the same semilinear square on the
actual function-field coefficients. -/
theorem functionFieldMap_semilinear_coefficients
    {k E : Type uCoefficientMap} [Field k] [Field E]
    {X Y : Scheme.{uCoefficientMap}} [IsIntegral X] [IsIntegral Y]
    (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of E))
    (f : Y ⟶ X) (hf : DenseRange f) (a : k →+* E)
    (h : f ≫ cX = cY ≫ Spec.map (CommRingCat.ofHom a)) :
    (f.denseFieldMap hf).comp (baseToFunctionField cX) =
      (baseToFunctionField cY).comp a := by
  rw [functionFieldMap_comp_baseToFunctionField, h, baseToFunctionField_comp_specMap]

end AlgebraicCurve
