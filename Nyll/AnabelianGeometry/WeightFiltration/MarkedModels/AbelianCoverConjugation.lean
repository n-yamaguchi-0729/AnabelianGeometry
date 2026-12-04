module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary

/-! # Arithmetic corrections and deck conjugation on the same primary cover group -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  (B : Subgroup P) [B.Normal] [CompactSpace B] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Conjugating successively acts by the original product of representatives. -/
theorem primaryConjugation_mul (g h : P) (a : AbelianProPQuotient ℓ B) :
    primaryConjugation ℓ B g (primaryConjugation ℓ B h a) =
      primaryConjugation ℓ B (g * h) a := by
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk ℓ B a
  simp only [primaryConjugation_apply_mk]
  apply congrArg (AbelianProPQuotient.mk ℓ B)
  apply Subtype.ext
  change g * (h * d.val * h⁻¹) * g⁻¹ = (g * h) * d.val * (g * h)⁻¹
  group

/-- Only the coset of a representative modulo the original geometric cover
group matters for conjugation on its primary abelianization. -/
theorem primaryConjugation_eq_of_mul_inv_mem (g h : P) (hgh : g * h⁻¹ ∈ B)
    (a : AbelianProPQuotient ℓ B) :
    primaryConjugation ℓ B g a = primaryConjugation ℓ B h a := by
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk ℓ B a
  let t : B := ⟨g * h⁻¹, hgh⟩
  let z := Subgroup.conjNormalContinuousMulEquiv B h d
  have ht : Subgroup.conjNormalContinuousMulEquiv B g d = t * z * t⁻¹ := by
    apply Subtype.ext
    change g * d.val * g⁻¹ = (g * h⁻¹) * (h * d.val * h⁻¹) * (g * h⁻¹)⁻¹
    group
  rw [primaryConjugation_apply_mk, primaryConjugation_apply_mk, ht]
  simp only [map_mul, map_inv, mul_comm (AbelianProPQuotient.mk ℓ B t), mul_inv_cancel_right]
  rfl

/-- Every arithmetic lift in the original top section commutes with geometric
deck conjugation on the primary abelianization of the same cover. -/
theorem primaryConjugation_commute_of_topCover
    (H D : Subgroup P) [H.Normal] [D.Normal] (hB : B = H ⊓ D)
    (s g : P) (hs : s ∈ H) (hg : g ∈ D) (a : AbelianProPQuotient ℓ B) :
    primaryConjugation ℓ B s (primaryConjugation ℓ B g a) =
      primaryConjugation ℓ B g (primaryConjugation ℓ B s a) := by
  rw [primaryConjugation_mul, primaryConjugation_mul]
  apply primaryConjugation_eq_of_mul_inv_mem B ℓ
  rw [hB, mul_inv_rev]
  constructor
  · rw [mul_assoc, ← mul_assoc g s⁻¹ g⁻¹]
    exact H.mul_mem hs ((inferInstance : H.Normal).conj_mem s⁻¹ (H.inv_mem hs) g)
  · have hh : s * g * s⁻¹ ∈ D := (inferInstance : D.Normal).conj_mem g hg s
    rw [← mul_assoc]
    exact D.mul_mem hh (D.inv_mem hg)

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
