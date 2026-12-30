/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic

/-! # Injectivity of differentials under extension of constants -/

public section

open AlgebraicCurve KaehlerDifferential

/-- A nonzero kernel vector would span the source. The universal derivation
would then vanish on the generators over the new constants, hence everywhere. -/
theorem AlgebraicCurve.kaehlerDifferential_map_injective_of_constantFieldExtension
    {K F E FE : Type*} [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]
    [PerfectField K] [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver E FE]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤) :
    Function.Injective (KaehlerDifferential.map K E F FE) := by
  rw [injective_iff_map_eq_zero]
  intro ω hω
  by_contra nonzero
  have killed (η : Ω[F⁄K]) : KaehlerDifferential.map K E F FE η = 0 := by
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' ω nonzero).mp
      IsCurveOver.finrank_kaehler η
    rw [map_smul, hω, smul_zero]
  have vanishes (z : FE) : D E FE z = 0 := by
    have hz : z ∈ IntermediateField.adjoin E (Set.range (algebraMap F FE)) := by
      rw [hgen]
      exact IntermediateField.mem_top
    refine IntermediateField.adjoin_induction E
      (motive := fun y _ => D E FE y = 0) ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, rfl⟩
      exact (KaehlerDifferential.map_D K E F FE x).symm.trans (killed (D K F x))
    · exact fun a => Derivation.map_algebraMap _ a
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro x _ hx
      rw [Derivation.leibniz_inv, hx, smul_zero]
    · intro x y _ _ hx hy
      rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  apply (top_ne_bot : (⊤ : Submodule FE Ω[FE⁄E]) ≠ ⊥)
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
  rintro _ ⟨z, rfl⟩
  exact vanishes z
