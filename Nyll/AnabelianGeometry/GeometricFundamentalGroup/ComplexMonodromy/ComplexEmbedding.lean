/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Embeddings into the complex numbers

A characteristic-zero field embeds into the complex numbers exactly
when its cardinality is at most the continuum. This applies to every
algebraic extension of a finitely generated characteristic-zero field,
including an algebraic closure used for geometric monodromy.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Cardinal

universe u v

/-- Cardinality is the only obstruction to embedding a characteristic-zero
field into the complex numbers. -/
theorem nonempty_complex_embedding_iff_cardinal_le_continuum
    (k : Type u) [Field k] [CharZero k] : Nonempty (k →+* ℂ) ↔ #k ≤ 𝔠 := by
  constructor
  · rintro ⟨f⟩
    have h := Cardinal.lift_mk_le'.mpr (show Nonempty (k ↪ ℂ) from ⟨⟨f, f.injective⟩⟩)
    simpa only [Cardinal.lift_id'.{0, u}, Cardinal.mk_complex, Cardinal.lift_continuum] using h
  intro hk
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hcard : #T = 𝔠 := by
    have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hT mk_le_aleph0 h, mk_complex]
  have hle : Cardinal.lift.{0} #B ≤ Cardinal.lift.{u} #T := by
    rw [lift_id'.{0, u}, hcard, lift_continuum]
    exact (mk_set_le B).trans hk
  obtain ⟨i⟩ := Cardinal.lift_mk_le'.mp hle
  let A := Algebra.adjoin ℚ (Set.range ((↑) : B → k))
  let e : A →ₐ[ℚ] ℂ := (MvPolynomial.aeval (((↑) : T → ℂ) ∘ i)).comp
    hB.1.aevalEquiv.symm.toAlgHom
  have he : Function.Injective e := by
    intro x y h
    apply hB.1.aevalEquiv.symm.injective
    exact (algebraicIndependent_iff_injective_aeval.mp (hT.1.comp i i.injective)) h
  let : Algebra A ℂ := e.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic A k := hB.isAlgebraic
  have : Module.IsTorsionFree A ℂ := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a z
    have hi : Function.Injective (algebraMap A ℂ) := he
    rw [Algebra.smul_def, mul_eq_zero, map_eq_zero_iff _ hi]
    exact id
  exact ⟨(IsAlgClosed.lift (R := A) (S := k) (M := ℂ)).toRingHom⟩

/-- Every algebraic extension of a finitely generated field of
characteristic zero admits an embedding into the complex numbers. -/
theorem nonempty_complex_embedding_of_fg_algebraic (k : Type u) (L : Type v)
    [Field k] [Field L] [CharZero k] [Field.FG k] [Algebra k L] [Algebra.IsAlgebraic k L] :
    Nonempty (L →+* ℂ) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨s, hs⟩ := Field.FG.finitely_generated (L := k)
  have hk : #k ≤ ℵ₀ := by
    rw [← mk_congr (Subfield.topEquiv (K := k)).toEquiv, ← hs]
    exact (Subfield.cardinalMk_closure_le_max _).trans (max_le mk_le_aleph0 le_rfl)
  apply (nonempty_complex_embedding_iff_cardinal_le_continuum L).mpr
  refine le_trans ?_ aleph0_le_continuum
  exact Cardinal.lift_le_aleph0.mp ((Algebra.IsAlgebraic.lift_cardinalMk_le_max k L).trans
    (sup_le (Cardinal.lift_le_aleph0.mpr hk) le_rfl))

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
