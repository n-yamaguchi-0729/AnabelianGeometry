/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionUnramified
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq

/-!
# Descent of normalized orders from a finite constant stage

Every original place has a prolongation to the actual finite constant extension.
Those extensions have ramification index one, so stagewise preservation of orders
descends through the literal coefficient and place-restriction squares.
-/

@[expose] public section

open AlgebraicCurve FunctionField

namespace AnabelianGeometry.FiniteField

variable (k K₁ K₂ Ω₁ Ω₂ : Type*)
  [Field k] [Finite k] [Field K₁] [Field K₂] [Field Ω₁] [Field Ω₂]
  [Algebra k K₁] [Algebra k K₂]
  [Algebra (RatFunc k) K₁] [Algebra (RatFunc k) K₂]
  [IsScalarTower k (RatFunc k) K₁] [IsScalarTower k (RatFunc k) K₂]
  [FunctionField k K₁] [FunctionField k K₂]
  [Algebra K₁ Ω₁] [Algebra K₂ Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  [IsScalarTower k K₁ Ω₁] [IsScalarTower k K₂ Ω₂]
  [IsSepClosed Ω₁] [IsSepClosed Ω₂]

/-- Preservation of orders on the actual constant extensions descends to every
original place through the same field and place maps. -/
theorem preserves_orders_of_fullConstantStage
    (n : ℕ) [NeZero n]
    (base : K₁ ≃+* K₂)
    (stage : fullConstantDegreeStage k K₁ Ω₁ n ≃+*
      fullConstantDegreeStage k K₂ Ω₂ n)
    (places : Place k K₁ ≃ Place k K₂)
    (stagePlaces : Place k (fullConstantDegreeStage k K₁ Ω₁ n) ≃
      Place k (fullConstantDegreeStage k K₂ Ω₂ n))
    (hbase : ∀ a : K₁,
      stage (algebraMap K₁ (fullConstantDegreeStage k K₁ Ω₁ n) a) =
        algebraMap K₂ (fullConstantDegreeStage k K₂ Ω₂ n) (base a))
    (hstage : ∀ w a, (stagePlaces w).ord (stage a) = w.ord a)
    (hplaces : ∀ w, (stagePlaces w).restrict K₂ = places (w.restrict K₁)) :
    ∀ (P : Place k K₁) (a : K₁), (places P).ord (base a) = P.ord a := by
  intro P a
  obtain ⟨w, hw⟩ :=
    Place.exists_restrict_eq (M := fullConstantDegreeStage k K₁ Ω₁ n) P
  have h := hstage w (algebraMap K₁ (fullConstantDegreeStage k K₁ Ω₁ n) a)
  rw [hbase a, ord_fullConstantDegreeStage_algebraMap k K₂ Ω₂ n,
    ord_fullConstantDegreeStage_algebraMap k K₁ Ω₁ n, hplaces w, hw] at h
  exact h

end AnabelianGeometry.FiniteField
