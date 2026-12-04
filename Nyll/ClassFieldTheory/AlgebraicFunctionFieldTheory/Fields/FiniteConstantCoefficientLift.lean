/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FullConstantStageComparison
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Finite constants through the original coefficient embedding

The existing finite-field range theorem puts each finite constant subfield
of the ambient field in the range of the specified coefficient embedding.
The inverse of that embedding onto its range recovers its actual coefficients.
The construction introduces no additional embedding or choice of ambient field.
-/

@[expose] public section

namespace FunctionField

variable (k κ Ω : Type*) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [Algebra k Ω] [IsSepClosed κ] [IsSepClosed Ω]
  (n : ℕ) [NeZero n] (a : κ →ₐ[k] Ω)

local notation "Eₙ" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k Ω n)

/-- The finite constant stage lies in the range of the specified original
coefficient embedding, by the existing finite-field range comparison. -/
theorem finiteConstantsInClosure_le_fieldRange : Eₙ ≤ a.fieldRange := by
  rw [← finiteConstantsInClosure_fieldRange k κ Ω n a]
  rintro _ ⟨c, rfl⟩
  exact ⟨(c : κ), rfl⟩

/-- Recover coefficients of the finite constant stage through the inverse
of the original embedding onto its actual range. -/
noncomputable def finiteConstantsInClosureLift : Eₙ →ₐ[k] κ :=
  a.equivFieldRange.symm.toAlgHom.comp
    (IntermediateField.inclusion (finiteConstantsInClosure_le_fieldRange k κ Ω n a))

/-- The recovered coefficient has exactly its original ambient value. -/
theorem finiteConstantsInClosureLift_apply (z : Eₙ) :
    a (finiteConstantsInClosureLift k κ Ω n a z) = (z : Ω) := by
  exact congrArg (fun y : a.fieldRange => (y : Ω))
    (a.equivFieldRange.apply_symm_apply
      (IntermediateField.inclusion (finiteConstantsInClosure_le_fieldRange k κ Ω n a) z))

end FunctionField
