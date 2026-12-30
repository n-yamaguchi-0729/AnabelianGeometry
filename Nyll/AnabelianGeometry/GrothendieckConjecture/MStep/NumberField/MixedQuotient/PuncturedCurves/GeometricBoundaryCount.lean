/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MixedNumericalBaseChange
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGaloisSplitGeometricBoundary
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # The literal geometric boundary count -/

public section

noncomputable section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Numerical reconstruction counts the literal punctures of the geometric compactification. -/
theorem literalGeometricBoundary_card_eq_closedBoundary
    {k K : Type} [Field k] [Field K] [IsAlgClosed K] {C X : Scheme}
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
    (b : Spec (.of K) ⟶ Spec (.of k)) [Nonempty (pullback b (j ≫ c) : Scheme)] :
    Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme)) =
      Nat.card {x : closedPoints (pullback c b : Scheme) //
        x.val ∉ Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom)} := by
  let a := coefficientModelMap b c j
  let I := pullbackSymmetry b c
  let a' := a ≫ I.hom
  let B := (Set.range a')ᶜ
  have hclosed (x : B) : IsClosed ({x.val} : Set ↥(pullback c b : Scheme)) :=
    (exists_geometricOpenBoundarySections c j b inferInstance).2.1 x
  let e₁ : ((Set.range a)ᶜ : Set ↥(pullback b c : Scheme)) ≃ B :=
    I.hom.homeomorph.toEquiv.subtypeEquiv (fun x => not_congr (by
      change x ∈ Set.range a ↔ I.hom x ∈ Set.range a'
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u, congrArg I.hom hu⟩
      · rintro ⟨u, hu⟩
        exact ⟨u, I.hom.homeomorph.injective hu⟩))
  let e₂ : B ≃ {x : closedPoints (pullback c b : Scheme) // x.val ∉ Set.range a'} :=
    { toFun x := ⟨⟨x.val, hclosed x⟩, x.property⟩
      invFun x := ⟨x.val.val, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact Nat.card_congr (e₁.trans e₂)

section TwoCurves

variable (k K : Type) [Field k] [Field K] [IsAlgClosed K] [Algebra k K] {C D X Y : Scheme}
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
  [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  [GeometricallyConnected c] [GeometricallyConnected d]
  (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]

local notation "b" => Spec.algebraMap k K
local notation "B₁" => {z : (pullback b c : Scheme) // z ∉ Set.range (coefficientModelMap b c j)}
local notation "B₂" => {z : (pullback b d : Scheme) // z ∉ Set.range (coefficientModelMap b d i)}
local notation "Z₁" => {z : closedPoints (pullback c b : Scheme) //
  Subtype.val z ∉ Set.range (coefficientModelMap b c j ≫ Iso.hom (pullbackSymmetry b c))}
local notation "Z₂" => {z : closedPoints (pullback d b : Scheme) //
  Subtype.val z ∉ Set.range (coefficientModelMap b d i ≫ Iso.hom (pullbackSymmetry b d))}

/-- The truncated invariant determines the literal puncture count once the first count is at
least three. -/
theorem literalBoundary_card_eq_of_truncation
    [Nonempty (pullback b (j ≫ c) : Scheme)] [Nonempty (pullback b (i ≫ d) : Scheme)]
    (hB₁ : 3 ≤ Nat.card B₁) (hNum : Nat.card Z₁ - 1 = Nat.card Z₂ - 1) :
    Nat.card B₁ = Nat.card B₂ := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  have : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  have h₁ : Nat.card B₁ = Nat.card Z₁ := literalGeometricBoundary_card_eq_closedBoundary c j b
  have h₂ : Nat.card B₂ = Nat.card Z₂ := literalGeometricBoundary_card_eq_closedBoundary d i b
  rw [← h₁, ← h₂] at hNum
  omega

end TwoCurves


end AnabelianGeometry.ArithmeticIsomorphisms
