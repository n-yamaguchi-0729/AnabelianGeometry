/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.HighGenusEtaleMixed
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.ThreeStepOpenCurveReconstruction
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers

/-! # Three-step reconstruction of hyperbolic curves over finite fields -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
  [Algebra k κ] [IsSepClosure k κ]
  {C D X Y : Scheme} [IsIntegral C] [IsIntegral D]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyIntegral c] [GeometricallyIntegral d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
  {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "π₂" => arithmeticFundamentalGroupHom k κ (i ≫ d) y
local notation "g₁" => SmoothProperCurve.geometricGenus k c
local notation "r₁" => Nat.card (GeometricBoundaryPoint k κ c j)

/-- The original marked three-step quotient determines the curve up to
scheme isomorphism. This includes proper curves and type (1,1). -/
theorem finiteField_threeStep_hyperbolic_scheme_isomorphism
    (hHyper : 0 < 2 * (g₁ : ℤ) - 2 + (r₁ : ℤ))
    (e : ArithmeticThreeStepQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticThreeStepProjection π₂ (e z) = arithmeticThreeStepProjection π₁ z) :
    Nonempty (X ≅ Y) := by
  by_cases h : Nonempty (GeometricBoundaryPoint k κ c j)
  · exact finiteField_threeStep_open_scheme_isomorphism k κ c d j i x y hHyper h e he
  have hr : ¬0 < r₁ := fun hp => h (Nat.card_pos_iff.mp hp).1
  have hg : 2 ≤ g₁ := by omega
  obtain ⟨ℓ, hbound, hprime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  have hPrime : ∃ ℓ ∈ (Set.univ : Set ℕ), ℓ.Prime ∧ ℓ ≠ ringChar k :=
    ⟨ℓ, Set.mem_univ _, hprime, ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self _) hbound)⟩
  obtain ⟨_, _, f, -⟩ :=
    EtaleFundamentalGroups.Tame.finiteField_etaleMixed_firstRealization_of_highGenus
      k κ c d j i x y Set.univ hPrime hg
      (mixedEquivOfThreeStep Set.univ π₁ π₂ e he)
      (mixedEquivOfThreeStep_over_base Set.univ π₁ π₂ e he)
  exact ⟨f⟩

end AnabelianGeometry.FiniteField
