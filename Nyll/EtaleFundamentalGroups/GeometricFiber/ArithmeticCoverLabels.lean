/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticConstantFieldStrictTransport

/-! # The original arithmetic labels of covers over a common finite field extension -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  [IsSepClosed κ] (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

local notation "bE" => Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "X_E" => Limits.pullback bE f
local notation "aE" => Limits.pullback.snd bE f
local notation "qE" => Limits.pullback.fst bE f
local notation "xE" => arithmeticConstantFieldLift k E κ f x
local notation "hxE" => arithmeticConstantFieldLift_comp k E κ f x
local notation "π" => arithmeticFundamentalGroupHom k κ f x

/-- The actual selected point over a constant cover has one computed label
correction, which remains the same on every pointed cover above it. -/
theorem arithmeticCover_constantField_labels
    {W : Scheme.{u}} (a : W ⟶ X_E) (y : Spec (.of Ω) ⟶ W)
    (hy : y ≫ a = xE) (hyX : y ≫ a ≫ aE = x) (g : π₁ᵉᵗ(y)) :
    let c := arithmeticConstantFieldComparisonOverE k E κ f x
    (arithmeticFundamentalGroupHom E κ (a ≫ qE) y g).restrictScalars k =
      c.restrictScalars k * π (pointedFundamentalGroupHom (a ≫ aE) y x hyX g) *
        (c.restrictScalars k)⁻¹ := by
  intro c
  let b := pointedFundamentalGroupHom a y xE hy
  have hq : arithmeticFundamentalGroupHom E κ qE xE (b g) =
      arithmeticFundamentalGroupHom E κ (a ≫ qE) y g :=
    arithmeticFundamentalGroupHom_pointed_comp E κ a qE y xE hy g
  have hp : π (pointedFundamentalGroupHom aE xE x hxE (b g)) =
      arithmeticFundamentalGroupHom k κ (aE ≫ f) xE (b g) :=
    arithmeticFundamentalGroupHom_pointed_comp k κ aE f xE x hxE (b g)
  have hcomp : pointedFundamentalGroupHom aE xE x hxE (b g) =
      pointedFundamentalGroupHom (a ≫ aE) y x hyX g :=
    DFunLike.congr_fun (pointedFundamentalGroupHom_comp a aE y xE x hy hxE) g
  rw [hcomp] at hp
  rw [← hq, hp]
  change (arithmeticFundamentalGroupHom E κ qE xE (b g)).restrictScalars k =
    c.restrictScalars k * arithmeticFundamentalGroupHom k κ (aE ≫ f) xE (b g) *
      (c.restrictScalars k)⁻¹
  rw [show c.restrictScalars k = fieldExtensionComparisonConjugator k E κ (xE ≫ qE) from
    arithmeticConstantFieldComparisonOverE_restrictScalars k E κ f x]
  exact (arithmeticConstantFieldLift_qE_comparison k E κ f x (b g)).1

end AlgebraicGeometry.FiniteEtale
