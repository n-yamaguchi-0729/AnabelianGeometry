/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CyclicInvariantArtin

/-! # A base unit representing the local fundamental class -/

@[expose] public section

noncomputable section

open CategoryTheory LocalClassFieldTheory LocalFieldTheory Module
open ClassFieldTower.Cohomology LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

namespace ClassFieldTheory.Brauer

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (E : FiniteGaloisIntermediateField K (SeparableClosure K))
  [IsCyclic Gal(E/K)] [IsAbelianGalois K E]
  (g : Gal(E/K)) (hg : ∀ x : Gal(E/K), x ∈ Subgroup.zpowers g)

private theorem eq_inv_of_cyclicCharacter {G : Type u} [Group G] [Fintype G]
    (s : G) (hs : ∀ x : G, x ∈ Subgroup.zpowers s) (a : G) {d : ℕ}
    (hd : Nat.card G = d) (h : finiteCyclicArithmeticCharacter s hs (Additive.ofMul a⁻¹) =
      (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) : a = s⁻¹ := by
  subst d
  apply inv_eq_iff_eq_inv.mp
  apply Additive.ofMul.injective
  refine finiteCyclicArithmeticCharacter_injective s hs (h.trans ?_)
  change _ = zmodToRationalCircle (Nat.card G) Nat.card_pos
    (finiteCyclicGeneratorCoordinate s hs s)
  rw [finiteCyclicGeneratorCoordinate_generator]
  simpa only [Int.cast_one] using (zmodToRationalCircle_intCast (Nat.card G) Nat.card_pos 1).symm

/-- A base unit representing the fundamental class has arithmetic Artin
symbol equal to the specified cyclic generator. -/
theorem exists_cyclicFundamentalClass_baseUnit :
    ∃ a : Kˣ, cyclicContinuousUnitClass K E g hg (Additive.ofMul a) = localFundamentalClass K E ∧
      LocalClassFieldTheory.abelianLocalArtinMap K E a = g⁻¹ := by
  have hs : Function.Surjective (cyclicContinuousUnitClass K E g hg) :=
    (continuousRelativeUnitsH2Equiv K E).symm.surjective.comp (cyclicUnitClass_surjective K E g hg)
  obtain ⟨b, hb⟩ := hs (localFundamentalClass K E)
  refine ⟨b.toMul, hb, ?_⟩
  refine eq_inv_of_cyclicCharacter g hg _ (IsGalois.card_aut_eq_finrank K E) ?_
  refine (localBrauerInvariant_cyclicBrauerClass_eq_artin K E g hg b.toMul).symm.trans ?_
  have hf := relativeLocalBrauerInvariant_fundamentalClass K E
  rw [relativeLocalBrauerInvariant, AddMonoidHom.comp_apply] at hf
  unfold cyclicBrauerClass
  exact (congrArg (localBrauerInvariant K) (congrArg (finiteInflation E) hb)).trans hf

end ClassFieldTheory.Brauer
