/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumHypersurfaceSeparation

/-!
# Ambient ideals from a punctured hypersurface separation

The component-intersection ideals attached to a separation of a principal
hypersurface can be pulled back through the quotient map.  This gives two
proper ideals of the ambient local ring whose intersection is the radical of
the principal ideal and whose sum is primary to the maximal ideal.
-/

@[expose] public section

noncomputable section

open IsLocalRing TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A separation by radical, nonmaximal ideals in a quotient lifts to the
ambient local ring. The intersection lifts to the radical of the kernel. -/
theorem exists_ambient_componentIntersectionIdeals_of_quotient
    {C : Type u} [CommRing C] [IsLocalRing C]
    (I : Ideal C) [IsLocalRing (C ⧸ I)]
    (h : ∃ a b : Ideal (C ⧸ I),
      a ≠ ⊤ ∧ b ≠ ⊤ ∧
      a ≠ maximalIdeal (C ⧸ I) ∧ b ≠ maximalIdeal (C ⧸ I) ∧
      a.IsRadical ∧ b.IsRadical ∧
      a ⊓ b = nilradical (C ⧸ I) ∧ (a ⊔ b).radical = maximalIdeal (C ⧸ I)) :
    ∃ A B : Ideal C,
      I ≤ A ∧ I ≤ B ∧ A ≠ ⊤ ∧ B ≠ ⊤ ∧
      A ≠ maximalIdeal C ∧ B ≠ maximalIdeal C ∧
      A.IsRadical ∧ B.IsRadical ∧
      A ⊓ B = I.radical ∧ (A ⊔ B).radical = maximalIdeal C := by
  obtain ⟨a, b, ha, hb, hma, hmb, hra, hrb, hinf, hsup⟩ := h
  let q := Ideal.Quotient.mk I
  let : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hbot : Ideal.comap q ⊥ = I := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hle (J : Ideal (C ⧸ I)) : I ≤ J.comap q :=
    hbot.ge.trans (Ideal.comap_mono bot_le)
  have hne (J : Ideal (C ⧸ I)) (hJ : J ≠ maximalIdeal (C ⧸ I)) :
      J.comap q ≠ maximalIdeal C := fun e =>
    hJ (Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
      (e.trans (IsLocalRing.maximalIdeal_comap q).symm))
  refine ⟨a.comap q, b.comap q, hle a, hle b, Ideal.comap_ne_top q ha,
    Ideal.comap_ne_top q hb, hne a hma, hne b hmb, hra.comap q, hrb.comap q, ?_, ?_⟩
  · change Ideal.comap q (a ⊓ b) = I.radical
    rw [hinf]
    exact (Ideal.comap_radical q ⊥).trans (congrArg Ideal.radical hbot)
  · have hlift : Ideal.comap q (a ⊔ b) = a.comap q ⊔ b.comap q := by
      rw [← Ideal.map_sup_comap_of_surjective q Ideal.Quotient.mk_surjective a b,
        Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, hbot]
      exact sup_eq_left.mpr ((hle a).trans le_sup_left)
    have e := congrArg (Ideal.comap q) hsup
    rw [Ideal.comap_radical, hlift, IsLocalRing.maximalIdeal_comap q] at e
    exact e

/-- Ambient form retaining the source-produced fact that both component
ideals are radical and nonmaximal. -/
theorem exists_radical_nonmaximal_ambient_componentIntersectionIdeals_of_open_puncture_partition
    {C : Type u} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    (hdim : ((3 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim C)
    (x : C) (hx : x ∈ maximalIdeal C) :
    let : Nontrivial (C ⧸ Ideal.span {x}) :=
      Ideal.Quotient.nontrivial_iff.mpr <|
        ne_top_of_le_ne_top (maximalIdeal.isMaximal C).ne_top <|
          (maximalIdeal C).span_singleton_le_iff_mem.mpr hx
    let : IsLocalRing (C ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
        Ideal.Quotient.mk_surjective
    ∀ {A₀ B₀ : Set (PrimeSpectrum (C ⧸ Ideal.span {x}))},
      IsOpen A₀ → IsOpen B₀ →
      A₀ ∪ B₀ =
        ({closedPoint (C ⧸ Ideal.span {x})}ᶜ :
          Set (PrimeSpectrum (C ⧸ Ideal.span {x}))) →
      Disjoint A₀ B₀ → A₀.Nonempty → B₀.Nonempty →
      ∃ a b : Ideal C,
        Ideal.span {x} ≤ a ∧ Ideal.span {x} ≤ b ∧
        a ≠ ⊤ ∧ b ≠ ⊤ ∧
        a ≠ maximalIdeal C ∧ b ≠ maximalIdeal C ∧
        a.IsRadical ∧ b.IsRadical ∧
        a ⊓ b = (Ideal.span {x}).radical ∧
        (a ⊔ b).radical = maximalIdeal C := by
  intro hD hlocal A₀ B₀ hAopen hBopen hcover hdisjoint hAnonempty hBnonempty
  exact exists_ambient_componentIntersectionIdeals_of_quotient (Ideal.span {x})
    (exists_radical_nonmaximal_componentIntersectionIdeals_of_open_puncture_partition
      hdim x hx hAopen hBopen hcover hdisjoint hAnonempty hBnonempty)

end AlgebraicGeometry.FiniteEtale

end
