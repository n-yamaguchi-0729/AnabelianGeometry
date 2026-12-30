module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCoverMarkedLifts

/-! # Matched lifts between the arithmetic groups of two cover models -/

public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v w

variable (sigma sigma' : Set ℕ) {P P' : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))
  (p : ℕ) [Fact p.Prime]

local notation "V" => abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U
local notation "H₁" => abelianFirstTopCoverOriginal sigma sigma' π U
local notation "H₂" => abelianFirstTopCoverOriginal sigma sigma' π'
  (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U)
local notation "B₁" => abelianFirstTopCoverGeometric sigma sigma' π U
local notation "B₂" => abelianFirstTopCoverGeometric sigma sigma' π'
  (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U)
local notation "q₁" => arithmeticMk sigma sigma' π.toMonoidHom.ker
local notation "q₂" => arithmeticMk sigma sigma' π'.toMonoidHom.ker
local notation "act₁" => abelianFirstTopCoverPrimaryAction sigma sigma' π U p
local notation "act₂" => abelianFirstTopCoverPrimaryAction sigma sigma' π'
  (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U) p

variable {R R' : Type u} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [Group R'] [TopologicalSpace R'] [IsTopologicalGroup R']
  {Λ : Type w} [Group Λ] [TopologicalSpace Λ]
  (ι : Λ →* Γ) (hι : Function.Injective ι)
  (r : R →ₜ* Λ) (r' : R' →ₜ* Λ)
  [CompactSpace r.toMonoidHom.ker] [CompactSpace r'.toMonoidHom.ker]
  (t : R →* P) (t' : R' →* P') (c c' : Λ)

include hι in
/-- The same marked comparison of the top geometric groups matches arithmetic model
conjugations and twists the coefficient label by the explicit relative conjugator. -/
theorem topCoverMarked_arithmeticModelPrimaryLifts
    (ht : t.range = (H₁ : Subgroup P)) (ht' : t'.range = (H₂ : Subgroup P'))
    (hl : ∀ g, ι (r g) = ι c * π (t g) * (ι c)⁻¹)
    (hl' : ∀ g, ι (r' g) = ι c' * π' (t' g) * (ι c')⁻¹)
    (A₁ : AbelianProPQuotient p r.toMonoidHom.ker ≃ₜ* AbelianProPQuotient p B₁)
    (A₂ : AbelianProPQuotient p r'.toMonoidHom.ker ≃ₜ* AbelianProPQuotient p B₂)
    (hA₁ : ∀ g a, A₁ (primaryConjugation p r.toMonoidHom.ker g a) = act₁ (t g) (A₁ a))
    (hA₂ : ∀ g a, A₂ (primaryConjugation p r'.toMonoidHom.ker g a) = act₂ (t' g) (A₂ a))
    (F : AbelianProPQuotient p B₁ ≃ₜ* AbelianProPQuotient p B₂)
    (hF : ∀ g g', e (q₁ g) = q₂ g' → ∀ a, F (act₁ g a) = act₂ g' (F a)) :
    let δ := c' * c⁻¹
    let J := A₁.trans (F.trans A₂.symm)
    ∀ g : R, ∃ g' : R', r' g' = δ * r g * δ⁻¹ ∧
      ∀ a, J (primaryConjugation p r.toMonoidHom.ker g a) =
        primaryConjugation p r'.toMonoidHom.ker g' (J a) := by
  intro δ J g
  have hgH : t g ∈ H₁ := by
    change t g ∈ (H₁ : Subgroup P)
    rw [← ht]
    exact ⟨g, rfl⟩
  obtain ⟨b, hb, hm, hπ⟩ := exists_topCoverMarked_arithmeticLift sigma sigma' π π' e he U (t g) hgH
  have hb' : b ∈ t'.range := by
    rw [ht']
    exact hb
  obtain ⟨g', hg'⟩ := hb'
  have hm' : e (q₁ (t g)) = q₂ (t' g') := by
    rw [hg']
    exact hm
  refine ⟨g', ?_, ?_⟩
  · apply hι
    calc
      ι (r' g') = ι c' * π' (t' g') * (ι c')⁻¹ := hl' g'
      _ = ι c' * π (t g) * (ι c')⁻¹ := by rw [hg', hπ]
      _ = (ι c' * (ι c)⁻¹) * (ι c * π (t g) * (ι c)⁻¹) * (ι c' * (ι c)⁻¹)⁻¹ := by group
      _ = ι (δ * r g * δ⁻¹) := by simp only [δ, map_mul, map_inv, hl]
  · intro a
    apply A₂.injective
    calc
      A₂ (J (primaryConjugation p r.toMonoidHom.ker g a)) =
          F (A₁ (primaryConjugation p r.toMonoidHom.ker g a)) := A₂.apply_symm_apply _
      _ = F (act₁ (t g) (A₁ a)) := congrArg F (hA₁ g a)
      _ = act₂ (t' g') (F (A₁ a)) := hF (t g) (t' g') hm' (A₁ a)
      _ = act₂ (t' g') (A₂ (J a)) := congrArg (act₂ (t' g')) (A₂.apply_symm_apply _).symm
      _ = A₂ (primaryConjugation p r'.toMonoidHom.ker g' (J a)) := (hA₂ g' (J a)).symm

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
