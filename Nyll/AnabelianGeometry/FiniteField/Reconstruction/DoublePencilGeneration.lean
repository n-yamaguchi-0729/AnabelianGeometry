/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.DoublePencilPoles
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Field generation by two double pencils

Use a pair of pencils with a shared pole and distinct second poles.
The pole fibers rule out descent of the second function to the first
rational subfield. The extension has prime degree.
-/

public section

namespace AlgebraicCurve.DoublePencil

open IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {x z : F} {q r s : Place K F}

private theorem fixes_adjoin (σ : F ≃ₐ[K] F) (h : σ x = x) (hz : z ∈ K⟮x⟯) : σ z = z := by
  refine adjoin_induction K (motive := fun t _ => σ t = t) ?_ (fun a => σ.commutes a)
    ?_ ?_ ?_ hz
  · intro t ht
    obtain rfl : t = x := ht
    exact h
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, ha, hb]

private theorem adjoin_pair_of_quadratic (hd : Module.finrank K⟮x⟯ F = 2)
    (hn : z ∉ K⟮x⟯) : adjoin K ({x, z} : Set F) = ⊤ := by
  have hs := isSimpleOrder_of_finrank_prime K⟮x⟯ F (by rw [hd]; exact Nat.prime_two)
  have hx : K⟮x⟯ ≤ adjoin K ({x, z} : Set F) :=
    adjoin_simple_le_iff.mpr (subset_adjoin K _ (Set.mem_insert x _))
  rcases hs.eq_bot_or_eq_top (extendScalars hx) with h | h
  · have hz : z ∈ extendScalars hx := subset_adjoin K _ (Or.inr rfl)
    rw [h, mem_bot] at hz
    obtain ⟨t, ht⟩ := hz
    exact (hn (ht ▸ t.property)).elim
  apply top_unique
  intro t _
  exact (mem_extendScalars hx).mp (by rw [h]; exact mem_top)

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- Two different supplementary poles suffice for generation, even
when the characteristic is two. -/
theorem SplitPoles.adjoin_pair (hx : SplitPoles x q r) (hz : SplitPoles z q s)
    (hrs : r ≠ s) : adjoin K ({x, z} : Set F) = ⊤ := by
  obtain ⟨σ, hσ, he, _⟩ := hx.exists_deck
  apply adjoin_pair_of_quadratic hx.finrank
  intro h
  have ho := Place.ord_smul σ q z
  rw [he, fixes_adjoin σ hσ h, hz.left] at ho
  have := hz.regular hx.1.symm hrs
  omega

end AlgebraicCurve.DoublePencil
