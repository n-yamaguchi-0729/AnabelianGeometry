/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IsGaloisGroup.Basic

/-!
# Detecting the full group by its fixed ring

A subgroup of a finite Galois group acting on a domain is the whole
group if its fixed elements are already in the base ring. The base
map need not be injective.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

variable {R B G : Type*} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]
  [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G R B]

/-- If every element fixed by a subgroup lies in the image of the base,
the subgroup equals the Galois group. -/
theorem subgroup_eq_top_of_fixed_le_range (H : Subgroup G)
    (h : ∀ b : B, (∀ g ∈ H, g • b = b) → ∃ q : R, algebraMap R B q = b) :
    H = ⊤ := by
  have : FaithfulSMul G B := IsGaloisGroup.faithful R
  have : IsGaloisGroup H R B :=
    ⟨inferInstance, inferInstance, ⟨fun b hb ↦ h b (fun g hg ↦ hb ⟨g, hg⟩)⟩⟩
  apply H.eq_top_of_card_eq
  exact Nat.card_congr ((IsGaloisGroup.mulEquivAlgEquiv H R B).trans
    (IsGaloisGroup.mulEquivAlgEquiv G R B).symm).toEquiv

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
