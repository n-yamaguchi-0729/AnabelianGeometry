/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.TranscendentalSeparable
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.IsAlgebraicAdjoinTranscendental

/-! # Separating coordinates over perfect fields -/

@[expose] public section

namespace AlgebraicCurve

open IntermediateField

/-- A separating transcendence basis of a finitely generated extension of transcendence degree
one gives a single separating coordinate. -/
theorem exists_separating_transcendental_of_trdeg_eq_one {K F : Type*}
    [Field K] [Field F] [Algebra K F] [PerfectField K] [Algebra.EssFiniteType K F]
    (htrdeg : Algebra.trdeg K F = 1) :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F := by
  obtain ⟨S, hS, hsep⟩ := (inferInstance : Algebra.IsSeparablyGenerated K F)
  have hSCard : Cardinal.mk S = Cardinal.mk PUnit := by
    rw [hS.cardinalMk_eq_trdeg, htrdeg, Cardinal.mk_eq_one PUnit]
  obtain ⟨e⟩ := Cardinal.eq.mp hSCard
  let t : S := e.symm PUnit.unit
  have hsingle : S = {(t : F)} := by
    ext x
    constructor
    · intro hx
      have he : (⟨x, hx⟩ : S) = t := e.injective (Subsingleton.elim _ _)
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val he)
    · intro h
      rw [Set.mem_singleton_iff.mp h]
      exact t.property
  have transfer (T : Set F) (hT : T = {(t : F)})
      (h : Algebra.IsSeparable (IntermediateField.adjoin K T) F) :
      Algebra.IsSeparable K⟮(t : F)⟯ F := by
    subst T
    exact h
  let _ : Algebra.IsSeparable K⟮(t : F)⟯ F := transfer S hsingle hsep
  have : Algebra.EssFiniteType K⟮(t : F)⟯ F := Algebra.EssFiniteType.of_comp K K⟮(t : F)⟯ F
  exact ⟨t, hS.1.transcendental t, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩

/-- A function field finite over a transcendental simple subextension admits a separating
coordinate over a perfect base field. -/
theorem exists_separating_transcendental_of_perfectField {K F : Type*}
    [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (htr : Transcendental K x) (hfd : FiniteDimensional K⟮x⟯ F) :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F := by
  have := hfd
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple hfd
  have : Algebra.IsAlgebraic K⟮x⟯ F := Algebra.IsAlgebraic.of_finite _ _
  exact exists_separating_transcendental_of_trdeg_eq_one
    (trdeg_eq_one_of_transcendental_of_isAlgebraic_adjoin htr)

end AlgebraicCurve
