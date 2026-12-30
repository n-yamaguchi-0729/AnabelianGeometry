/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.KrullDimension

/-!
# Dimension drop for a proper closed subspace

Bound all heights simultaneously by that of the full space. This does
not need a chain attaining the supremum or a Noetherian hypothesis.
-/

@[expose] public section

open Set Order TopologicalSpace Topology

universe u

private theorem dimensionDrop {A B : Type u} [PartialOrder A] [PartialOrder B]
    (f : A → B) (mono : StrictMono f) (b : B) (below : ∀ a, f a < b) :
    krullDim A + 1 ≤ krullDim B := by
  cases isEmpty_or_nonempty A with
  | inl _ =>
    rw [krullDim_eq_bot]
    exact bot_le
  | inr _ =>
    have h : (⨆ a : A, height a) + 1 ≤ height b := by
      rw [ENat.iSup_add]
      refine iSup_le fun a => ?_
      exact (add_le_add (height_le_height_apply_of_strictMono f mono a) (le_refl 1)).trans
        (height_add_one_le (below a))
    rw [krullDim_eq_iSup_height_of_nonempty]
    refine le_trans ?_ (height_le_krullDim b)
    exact_mod_cast h

theorem IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne
    {X : Type u} [TopologicalSpace X] {Y Z : Set X}
    (hZ : IsIrreducible Z) (hY : IsClosed Y) (hYZ : Y ⊆ Z) (hne : Y ≠ Z) :
    topologicalKrullDim Y + 1 ≤ topologicalKrullDim Z := by
  have : IrreducibleSpace Z := Subtype.irreducibleSpace hZ
  let whole : IrreducibleCloseds Z :=
    { carrier := univ, isIrreducible' := IrreducibleSpace.isIrreducible_univ Z,
      isClosed' := isClosed_univ }
  let j := inclusion hYZ
  obtain ⟨z, hz, outside⟩ := Set.exists_of_ssubset (show Y ⊂ Z from ⟨hYZ, fun h =>
    hne (Set.Subset.antisymm hYZ h)⟩)
  refine dimensionDrop (IrreducibleCloseds.map j (continuous_inclusion hYZ))
    (IrreducibleCloseds.map_strictMono_of_isInducing (IsEmbedding.inclusion hYZ).isInducing)
    whole fun C => lt_of_le_not_ge (fun _ _ => trivial) ?_
  intro contains
  have inside : ((IrreducibleCloseds.map j (continuous_inclusion hYZ) C) : Set Z) ⊆
      Subtype.val ⁻¹' Y := by
    rw [IrreducibleCloseds.coe_map]
    exact (hY.preimage continuous_subtypeVal).closure_subset_iff.mpr
      (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  exact outside (inside (contains (show (⟨z, hz⟩ : Z) ∈ whole from trivial)))
