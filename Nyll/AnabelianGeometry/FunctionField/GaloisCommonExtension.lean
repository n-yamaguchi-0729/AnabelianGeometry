/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A common finite Galois extension for two separable pencils -/

public section

universe u

open IntermediateField

namespace AnabelianGeometry.FunctionField

private theorem exists_finite_galois_over_embedding
    {R F Ω : Type u} [Field R] [Field F] [Algebra R F]
    [FiniteDimensional R F] [Algebra.IsSeparable R F]
    [Field Ω] [Algebra R Ω] [Normal R Ω] (f : F →ₐ[R] Ω) :
    ∃ S : FiniteGaloisIntermediateField R Ω, f.fieldRange ≤ S.toIntermediateField := by
  let : Algebra F Ω := f.toRingHom.toAlgebra
  have : IsScalarTower R F Ω := IsScalarTower.of_algebraMap_eq fun b => (f.commutes b).symm
  let S : FiniteGaloisIntermediateField R Ω :=
    { normalClosure R F Ω with
      finiteDimensional := normalClosure.is_finiteDimensional R F Ω
      isGalois := IsGalois.normalClosure_of_isSeparable R F Ω }
  exact ⟨S, f.fieldRange_le_normalClosure⟩

/-- Both finite separable fields embed over the common base in one finite
Galois extension, in the same universe as the given fields. -/
theorem exists_common_finite_galois_extension (R F G : Type u)
    [Field R] [Field F] [Field G] [Algebra R F] [Algebra R G]
    [FiniteDimensional R F] [Algebra.IsSeparable R F]
    [FiniteDimensional R G] [Algebra.IsSeparable R G] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L)
      (_ : FiniteDimensional R L) (_ : IsGalois R L),
      Nonempty (F →ₐ[R] L) ∧ Nonempty (G →ₐ[R] L) := by
  let f : F →ₐ[R] AlgebraicClosure R := IsAlgClosed.lift
  let g : G →ₐ[R] AlgebraicClosure R := IsAlgClosed.lift
  obtain ⟨S, hS⟩ := exists_finite_galois_over_embedding f
  obtain ⟨T, hT⟩ := exists_finite_galois_over_embedding g
  let U := S ⊔ T
  have hf : f.fieldRange ≤ U.toIntermediateField :=
    hS.trans ((FiniteGaloisIntermediateField.le_iff S U).mp le_sup_left)
  have hg : g.fieldRange ≤ U.toIntermediateField :=
    hT.trans ((FiniteGaloisIntermediateField.le_iff T U).mp le_sup_right)
  exact ⟨U, inferInstance, inferInstance, U.finiteDimensional, U.isGalois,
    ⟨f.codRestrict _ fun a => hf ⟨a, rfl⟩⟩, ⟨g.codRestrict _ fun a => hg ⟨a, rfl⟩⟩⟩

end AnabelianGeometry.FunctionField
