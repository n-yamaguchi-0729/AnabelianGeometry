/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointSeparation

/-! # Recovering the open-point correspondence from a pointed Abel image -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

attribute [local instance] filteredCommGrpHasColimitsOfShape

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  {T : Over (Spec (.of k))}

local notation "U" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ c)

/-- A common base point cancels upon taking differences. -/
theorem modulusAbelDifferencePoint_div (x y b : T ⟶ U) :
    modulusAbelDifferencePoint c D x b / modulusAbelDifferencePoint c D y b =
      modulusAbelDifferencePoint c D x y := by
  have h : modulusAbelDifferenceClass c D x b / modulusAbelDifferenceClass c D y b =
      modulusAbelDifferenceClass c D x y := by
    apply Subtype.ext
    exact div_div_div_cancel_right (modulusAbelPointClass c (modulusCurveMap D) x)
      (modulusAbelPointClass c (modulusCurveMap D) y)
      (modulusAbelPointClass c (modulusCurveMap D) b)
  let m : modulusPicardZeroSubgroup c (modulusCurveMap D) T →*
      (modulusPicardZeroGroupSheaf c (modulusCurveMap D)).obj.obj (Opposite.op T) :=
    ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (modulusPicardZeroGroupPresheaf c (modulusCurveMap D))).app (Opposite.op T)).hom
  let χ := (pointEquiv c D T).symm.toMonoidHom.comp m
  exact (map_div χ (modulusAbelDifferenceClass c D x b)
    (modulusAbelDifferenceClass c D y b)).symm.trans (congrArg χ h)

/-- A point has zero Abel difference from itself. -/
theorem modulusAbelDifferencePoint_self (b : T ⟶ U) :
    modulusAbelDifferencePoint c D b b = 1 :=
  (modulusAbelDifferencePoint_div c D b b b).symm.trans (div_self' _)

end AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral X₁]
  [IsIntegral C₂] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]
  {d₁ d₂ : ℕ} (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))
  (hD₁ : let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    (boundaryCurveModel c₁ j₁).functionFieldModulus D₁ = Inertia.openSourceBoundaryModulus c₁ j₁)
  (hD₂ : let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "S" => Over.mk (specMap k L)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "i₁" => tameBoundaryComplementHom c₁ j₁ D₁ hD₁
local notation "i₂" => tameBoundaryComplementHom c₂ j₂ D₂ hD₂

local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)

/-- For hyperbolic curves equality of the pointed images determines
a unique bijection on all open points, with both base points prescribed. -/
theorem existsUnique_pointEquiv_of_abelImage
    (hg₁ : 0 < geometricGenus k c₁ ∨
      2 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k L c₁ j₁))
    (hg₂ : 0 < geometricGenus k c₂ ∨
      2 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k L c₂ j₂))
    (b₁ : S ⟶ O₁) (b₂ : S ⟶ O₂) (ψ : (S ⟶ J₁) ≃* (S ⟶ J₂))
    (hψ : ψ '' Set.range (fun x : S ⟶ O₁ =>
      modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (b₁ ≫ i₁)) =
      Set.range (fun x : S ⟶ O₂ =>
        modulusAbelDifferencePoint c₂ D₂ (x ≫ i₂) (b₂ ≫ i₂))) :
    ∃! w : (S ⟶ O₁) ≃ (S ⟶ O₂), w b₁ = b₂ ∧
      ∀ x y : S ⟶ O₁, ψ (modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (y ≫ i₁)) =
        modulusAbelDifferencePoint c₂ D₂ (w x ≫ i₂) (w y ≫ i₂) := by
  let A (x : S ⟶ O₁) := modulusAbelDifferencePoint c₁ D₁ (x ≫ i₁) (b₁ ≫ i₁)
  let B (y : S ⟶ O₂) := modulusAbelDifferencePoint c₂ D₂ (y ≫ i₂) (b₂ ≫ i₂)
  have heq : ψ '' Set.range A = Set.range B := hψ
  have ha : Function.Injective A :=
    geometricAbel_injective L c₁ j₁ D₁ hD₁ hg₁ b₁
  have hb : Function.Injective B :=
    geometricAbel_injective L c₂ j₂ D₂ hD₂ hg₂ b₂
  have hm : ∀ x, ∃ y, B y = ψ (A x) := by
    intro x
    change ψ (A x) ∈ Set.range B
    rw [← heq]
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  choose f hf using hm
  have hi : Function.Injective f := fun x y h =>
    ha (ψ.injective ((hf x).symm.trans ((congrArg B h).trans (hf y))))
  have hs : Function.Surjective f := by
    intro y
    have h : B y ∈ ψ '' Set.range A := by
      rw [heq]
      exact ⟨y, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, he⟩ := h
    exact ⟨x, hb ((hf x).trans he)⟩
  let w := Equiv.ofBijective f ⟨hi, hs⟩
  have hw (x) : B (w x) = ψ (A x) := hf x
  have hb' : w b₁ = b₂ := by
    apply hb
    rw [hw]
    unfold A B
    rw [modulusAbelDifferencePoint_self, map_one, modulusAbelDifferencePoint_self]
  refine ⟨w, ⟨hb', ?_⟩, ?_⟩
  · intro x y
    rw [← modulusAbelDifferencePoint_div c₁ D₁ _ _ (b₁ ≫ i₁), map_div]
    exact (congrArg₂ (· / ·) (hw x).symm (hw y).symm).trans
      (modulusAbelDifferencePoint_div c₂ D₂ _ _ (b₂ ≫ i₂))
  · rintro v ⟨hv, h⟩
    apply Equiv.ext
    intro x
    apply hb
    rw [hw]
    have he := h x b₁
    rw [hv] at he
    exact he.symm

end EtaleFundamentalGroups.Tame
