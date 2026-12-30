/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumHypersurfaceDisconnectedReduction

/-!
# Power data from a disconnected punctured hypersurface

This file converts the ideal-theoretic separation attached to a disconnected
punctured hypersurface into the two power containments used by complete-local
intersection arguments.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The two radical equalities give power containments for the closed point
and the product of the two component ideals. -/
theorem exists_componentIdeal_powers_of_radical_eq
    {C : Type u} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    {I a b : Ideal C} (hinf : a ⊓ b = I.radical) (hsup : (a ⊔ b).radical = maximalIdeal C) :
    ∃ n k : ℕ, (maximalIdeal C) ^ n ≤ a ⊔ b ∧ (a * b) ^ k ≤ I := by
  obtain ⟨n, hn⟩ :=
    (a ⊔ b).exists_radical_pow_le_of_fg (a ⊔ b).radical.fg_of_isNoetherianRing
  have hprod : a * b ≤ I.radical := by
    rw [← hinf]
    exact Ideal.mul_le_inf
  obtain ⟨k, hk⟩ :=
    Ideal.exists_pow_le_of_le_radical_of_fg hprod (a * b).fg_of_isNoetherianRing
  rw [hsup] at hn
  exact ⟨n, k, hn, hk⟩

/-- Strengthened power data retaining that both component ideals are radical
and nonmaximal. -/
theorem exists_radical_completeIntersectionPowerData_of_not_connectedSpace
    {C : Type u} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    (hdim : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim C)
    (x : C) (hx : x ∈ maximalIdeal C) :
    letI : Nontrivial (C ⧸ Ideal.span {x}) :=
      Ideal.Quotient.nontrivial_iff.mpr <|
        ne_top_of_le_ne_top (maximalIdeal.isMaximal C).ne_top <|
          (maximalIdeal C).span_singleton_le_iff_mem.mpr hx
    letI : IsLocalRing (C ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
        Ideal.Quotient.mk_surjective
    ¬ ConnectedSpace
        (Scheme.puncturedSpectrum (C ⧸ Ideal.span {x})) →
      ∃ a b : Ideal C, ∃ n k : ℕ,
        Ideal.span {x} ≤ a ∧ Ideal.span {x} ≤ b ∧
        a ≠ ⊤ ∧ b ≠ ⊤ ∧
        a ≠ maximalIdeal C ∧ b ≠ maximalIdeal C ∧
        a.IsRadical ∧ b.IsRadical ∧
        a ⊓ b = (Ideal.span {x}).radical ∧
        (a ⊔ b).radical = maximalIdeal C ∧
        (maximalIdeal C) ^ n ≤ a ⊔ b ∧
        (a * b) ^ k ≤ Ideal.span {x} := by
  let D := C ⧸ Ideal.span {x}
  let : Nontrivial D :=
    Ideal.Quotient.nontrivial_iff.mpr <|
      ne_top_of_le_ne_top (maximalIdeal.isMaximal C).ne_top <|
        (maximalIdeal C).span_singleton_le_iff_mem.mpr hx
  let : IsLocalRing D :=
    IsLocalRing.of_surjective'
      (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
  intro hnot
  obtain ⟨a, b, hxa, hxb, ha, hb, ham, hbm, haRadical, hbRadical,
      hinf, hsup⟩ :=
    exists_radical_nonmaximal_ambient_componentIntersectionIdeals_of_not_connectedSpace
      hdim x hx hnot
  obtain ⟨n, k, hn, hk⟩ := exists_componentIdeal_powers_of_radical_eq hinf hsup
  exact
    ⟨a, b, n, k, hxa, hxb, ha, hb, ham, hbm, haRadical, hbRadical,
      hinf, hsup, hn, hk⟩

end AlgebraicGeometry.FiniteEtale

end
