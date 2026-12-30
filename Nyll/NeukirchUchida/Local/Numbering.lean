/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Lower

/-! # Reading successive lower groups from upper numbering -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration

variable (K E : Type*) [Field K] [Field E] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

/-- Lower filtration at the nonnegative integers for the canonical
extension of the local valuation. -/
def integralLower : DiscreteValuationField.AntitoneNormalSubgroupFiltration Gal(E/K) :=
  lowerRamificationFiltrationOfUniqueExtension
    (base := (localCompleteDVF K).toDVF) (target := (chosenLocalExtensionCompleteDVF K E).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E)

theorem upper_at_herbrand (s : ℝ) :
    localUpperRamificationGroup K E ((integralLower K E).herbrandFunction s) =
      localLowerRamificationGroup K E s :=
  upperRamificationGroupOfUniqueExtension_herbrandFunction
    (base := (localCompleteDVF K).toDVF) (target := (chosenLocalExtensionCompleteDVF K E).toDVF)
    (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E) s

private theorem lower_on_step (n : ℕ) {s : ℝ} (h₁ : n < s) (h₂ : s ≤ (↑(n + 1 : ℕ) : ℝ)) :
    localLowerRamificationGroup K E s = (integralLower K E).lower (n + 1) := by
  have hc : ⌈s⌉ = ((n + 1 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, Int.cast_natCast]
    exact ⟨by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h₁, h₂⟩
  have he : realRamificationExponent s = realRamificationExponent (↑(n + 1 : ℕ) : ℝ) := by
    unfold realRamificationExponent
    rw [Int.ceil_add_one, Int.ceil_add_one, hc, Int.ceil_natCast]
  change _ = localLowerRamificationGroup K E (↑(n + 1 : ℕ) : ℝ)
  ext g
  unfold localLowerRamificationGroup
  rw [mem_lowerRamificationGroup_iff
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E),
    mem_lowerRamificationGroup_iff
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E)]
  unfold realRamificationIdeal
  rw [he]

/-- Every point just past the upper index of `n`, up to and including
the index of `n+1`, recovers the next lower group. -/
theorem upper_on_step (n : ℕ) {t : ℝ}
    (h₁ : (integralLower K E).herbrandFunction n < t)
    (h₂ : t ≤ (integralLower K E).herbrandFunction (↑(n + 1 : ℕ) : ℝ)) :
    localUpperRamificationGroup K E t = (integralLower K E).lower (n + 1) := by
  obtain ⟨s, rfl⟩ := (integralLower K E).herbrandFunction_surjective t
  rw [upper_at_herbrand]
  have hm := (integralLower K E).herbrandFunction_strictMono
  exact lower_on_step K E n (hm.lt_iff_lt.mp h₁) (hm.le_iff_le.mp h₂)

end Nyll.NeukirchUchida.Local
