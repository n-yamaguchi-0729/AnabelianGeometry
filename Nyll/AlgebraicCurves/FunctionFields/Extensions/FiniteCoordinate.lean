/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.IsAlgebraicAdjoinTranscendental
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Finite coordinate projections over arbitrary fields -/

public section

namespace AlgebraicCurve

open IntermediateField

/-- A transcendental coordinate in a finitely generated field of
transcendence degree one gives a finite projection, including over
an imperfect coefficient field. -/
theorem finiteDimensional_adjoin_of_trdeg_eq_one {K F : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra.EssFiniteType K F] (hd : Algebra.trdeg K F = 1)
    {t : F} (ht : Transcendental K t) : FiniteDimensional K⟮t⟯ F := by
  have hi : AlgebraicIndependent K (fun _ : Fin 1 ↦ t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hb : IsTranscendenceBasis K (fun _ : Fin 1 ↦ t) := by
    apply hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    simpa only [Cardinal.mk_fin, Nat.cast_one, Cardinal.lift_one,
      Cardinal.lift_le_one_iff] using hd.le
  have ha := hb.isAlgebraic_field
  rw [Set.range_const] at ha
  have : Algebra.EssFiniteType K⟮t⟯ F := Algebra.EssFiniteType.of_comp K K⟮t⟯ F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end AlgebraicCurve
