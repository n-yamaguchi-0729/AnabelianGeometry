/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic

import Mathlib.RingTheory.RingHom.EssFiniteType
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

/-!
# EssFiniteType functionField

The function field of an integral scheme locally of finite type over a field is essentially of
finite type over that field.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs.EssFiniteType_functionField

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem _root_.AlgebraicCurve.essFiniteType_functionField
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [LocallyOfFiniteType c] :
    letI := (baseToFunctionField c).toAlgebra
    Algebra.EssFiniteType K C.functionField := by
  let η := genericPoint C
  let q : K →+* (Spec (.of K)).presheaf.stalk (c η) := (StructureSheaf.toStalk K (c η)).hom
  have hq : q.EssFiniteType :=
    (RingHom.FiniteType.of_surjective q (fieldBaseStalkAlgebraMap_surjective
      (Subsingleton.elim _ _))).essFiniteType
  have hmap : baseToFunctionField c = (c.stalkMap η).hom.comp q := by
    ext a
    change (C.presheaf.germ ⊤ η trivial).hom (c.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom a)) =
      (c.stalkMap η).hom ((StructureSheaf.toStalk K (c η)).hom a)
    exact (c.germ_stalkMap_apply ⊤ η trivial ((Scheme.ΓSpecIso (.of K)).inv.hom a)).symm
  change (baseToFunctionField c).EssFiniteType
  rw [hmap]
  exact RingHom.EssFiniteType.comp hq (LocallyOfFiniteType.stalkMap c η)

end AlgebraicCurves.FunctionFields.Proofs.EssFiniteType_functionField
end ProofImplementation
