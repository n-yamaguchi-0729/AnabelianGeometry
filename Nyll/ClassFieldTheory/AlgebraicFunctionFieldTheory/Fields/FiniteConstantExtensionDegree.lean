/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantClosure

/-! # Finite extensions of a prescribed relative constant degree -/

@[expose] public section

noncomputable section

namespace FunctionField

variable (k Ω : Type*) [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsSepClosed Ω]

/-- An actual finite constant extension of any prescribed positive relative
degree contains the specified original constants inside the same closure.
Its relative coefficient map is the literal intermediate-field inclusion. -/
theorem exists_finiteConstantExtension_of_degree
    (E : IntermediateField k Ω) [FiniteDimensional k E] (n : ℕ) [NeZero n] :
    ∃ (F : IntermediateField k Ω) (hF : FiniteDimensional k F),
      have _ : FiniteDimensional k F := hF
      ∃ hEF : E ≤ F,
        let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
        Module.finrank E F = n := by
  let m := Module.finrank k E * n
  have : NeZero m :=
    ⟨Nat.mul_ne_zero (Module.finrank_pos (R := k) (M := E)).ne' (NeZero.ne n)⟩
  let F := (finiteConstantsInClosure k Ω m).toIntermediateField
  have hEF : E ≤ F := le_finiteConstantsInClosure_of_finrank_dvd k Ω E m
    (dvd_mul_right (Module.finrank k E) n)
  refine ⟨F, inferInstance, hEF, ?_⟩
  intro coefficient
  have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : FiniteDimensional E F := FiniteDimensional.right k E F
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := E))
  have : Module.Free E F := Module.Free.of_divisionRing E F
  exact (Module.finrank_mul_finrank k E F).trans
    (finrank_finiteConstantsInClosure k Ω m)

end FunctionField
