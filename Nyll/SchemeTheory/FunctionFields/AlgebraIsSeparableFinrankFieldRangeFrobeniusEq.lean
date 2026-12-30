/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.Finite.Basic
public import StacksFrontier.FieldTheory.SeparableCompositumFrobenius

/-! # Separability detected by an element outside the Frobenius range -/

@[expose] public section

/-- If the Frobenius subfield has index `p`, a finite extension is separable whenever the
base contains an element outside that subfield. -/
theorem Algebra.IsSeparable.of_finrank_fieldRange_frobenius_eq
    {E F : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hdeg : Module.finrank (frobenius F p).fieldRange F = p)
    (y : E) (hy : algebraMap E F y ∉ (frobenius F p).fieldRange) :
    Algebra.IsSeparable E F := by
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have hcompositum : compositumFrobenius (ZMod p) F p = (frobenius F p).fieldRange := by
    refine le_antisymm (Subfield.closure_le.mpr ?_) ?_
    · rintro a (⟨b, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨algebraMap (ZMod p) F b, by rw [frobenius_def, ← map_pow, ZMod.pow_card]⟩
      · exact ⟨b, rfl⟩
    · rintro a ⟨b, rfl⟩
      exact Subfield.subset_closure (Or.inr ⟨b, rfl⟩)
  have hbase : ∀ a : ZMod p, algebraMap (ZMod p) F a ∈ (algebraMap E F).fieldRange := by
    intro a
    refine ⟨(a.val : E), ?_⟩
    rw [map_natCast, ← map_natCast (algebraMap (ZMod p) F) a.val, ZMod.natCast_zmod_val]
  exact isSeparable_of_notMem_compositumFrobenius (k := ZMod p) (f := y) p
    (by rwa [hcompositum]) hbase (by rwa [hcompositum])
