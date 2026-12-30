/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition

/-!
# Place ramification Index Along comp
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_comp

open IsDedekindDomain AlgebraicCurve

private theorem equal_factors {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : Place K L) {a b : ℕ}
    (h : ∀ t : L, (a : ℤ) * v.ord t = (b : ℤ) * v.ord t) : a = b := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have eq := h t
  rw [ht, mul_one, mul_one] at eq
  exact_mod_cast eq

theorem _root_.AlgebraicCurve.Place.ramificationIndexAlong_comp {K F F' F'' : Type*} [Field K]
  [Field F] [Field F'] [Field F''] [Algebra K F] [Algebra K F'] [Algebra K F''] (φ : F →ₐ[K] F') (χ
  : F' →ₐ[K] F'') (hφ : φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp
  φ).toRingHom.IsIntegral) (W : Place K F'') : Place.ramificationIndexAlong (χ.comp φ) W =
  Place.ramificationIndexAlong χ W * Place.ramificationIndexAlong φ (W.restrictAlong χ hχ) := by
  apply equal_factors (W.restrictAlong (χ.comp φ) hχφ)
  intro t
  rw [← W.ord_restrictAlong (χ.comp φ) hχφ t, AlgHom.comp_apply,
    W.ord_restrictAlong χ hχ, (W.restrictAlong χ hχ).ord_restrictAlong φ hφ,
    Place.restrictAlong_restrictAlong φ χ hφ hχ hχφ, Nat.cast_mul, mul_assoc]

end AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_comp
end ProofImplementation

namespace AlgebraicCurve.Place

/-- The ramification index of a place in a tower is the product of the two restriction indices. -/
theorem ramificationIndex_eq_mul_ramificationIndex_restrict
    {K F E M : Type*} [Field K] [Field F] [Field E] [Field M]
    [Algebra K F] [Algebra K E] [Algebra K M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [IsScalarTower K F E] [IsScalarTower K E M] [IsScalarTower K F M]
    [Algebra.IsIntegral F E] [Algebra.IsIntegral E M] (W : Place K M) :
    W.ramificationIndex F = W.ramificationIndex E * (W.restrict E).ramificationIndex F := by
  have : Algebra.IsIntegral F M := Algebra.IsIntegral.trans E
  apply AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_comp.equal_factors
    (W.restrict F)
  intro t
  rw [← W.ord_restrict t, IsScalarTower.algebraMap_apply F E M t,
    W.ord_restrict (algebraMap F E t), (W.restrict E).ord_restrict t,
    restrict_restrict_eq_restrict, Nat.cast_mul, mul_assoc]

end AlgebraicCurve.Place
