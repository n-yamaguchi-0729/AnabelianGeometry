/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.TwoPointDivisorRatios

/-!
# Moving the evaluation pair by a compatible automorphism

An automorphism on each side that respects the correspondence of
places gives a second pair with exactly the same scalar comparison.
-/

public section

namespace AlgebraicCurve.Modulus.MatchesNormalizedValues

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
  {e : Place K F ≃ Place K G} {p q : Place K F} {ρ : K ≃* K}

private theorem pull_value (σ : F ≃ₐ[K] F) {x : F} {a : K}
    (h : (σ • p).HasValue x a) : p.HasValue (σ.symm x) a := by
  rw [← Place.hasValue_smul_iff σ, σ.apply_symm_apply]
  exact h

private theorem pull_order (σ : F ≃ₐ[K] F) (v : Place K F) (x : F) :
    v.ord (σ.symm x) = (σ • v).ord x := by
  rw [← Place.ord_smul σ, σ.apply_symm_apply]

/-- Evaluation ratios are transported also at the translated marks. -/
theorem move (h : MatchesNormalizedValues e p q ρ) (σ : F ≃ₐ[K] F) (τ : G ≃ₐ[K] G)
    (hc : ∀ v, e (σ • v) = τ • e v) :
    MatchesNormalizedValues e (σ • p) (σ • q) ρ := by
  intro f g a b ha hb hf hf' hg hg' ho
  rw [hc] at hg hg'
  refine h _ _ _ _ ha hb (pull_value σ hf) (pull_value σ hf')
    (pull_value τ hg) (pull_value τ hg') ?_
  intro v
  rw [pull_order, pull_order, ← hc, ho]

end AlgebraicCurve.Modulus.MatchesNormalizedValues
