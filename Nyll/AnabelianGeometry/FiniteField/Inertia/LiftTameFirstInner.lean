/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.FirstGeometricInteriorDetection
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.TameFirstOrbitDetection
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.ProCGroups.Abelian.FirstMapInnerLift

/-! # Recovering the entire first map from a tame comparison in positive genus -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyConnected c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))
local notation "ρ" => tameArithmeticProjection k κ c₂ j₂ η₂
local notation "q" => firstMapOverBase π₂ ρ (tameProjection c₂ j₂ η₂)
  (tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂)

/-- For a positive-genus target, two marked first maps preserving the
closed decomposition groups are already geometrically inner equivalent
if they become so after projection to the target tame first quotient.
Their geometric maps agree including the wild part. -/
theorem markedFirst_geometric_eq_and_inner_of_tameFirst_inner
    (hg : 0 < SmoothProperCurve.geometricGenus k c₂) (e f : P₁ ≃ₜ* P₂)
    (he : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
    (hf : ∀ g, arithmeticFirstProjection π₂ (f g) = arithmeticFirstProjection π₁ g)
    (heD : ∀ x : FirstCoverClosedPoint j₁ Ω₁ π₁, ∃ y : FirstCoverClosedPoint j₂ Ω₂ π₂,
      (MulAction.stabilizer P₁ x.val).map e.toMonoidHom = MulAction.stabilizer P₂ y.val)
    (hfD : ∀ x : FirstCoverClosedPoint j₁ Ω₁ π₁, ∃ y : FirstCoverClosedPoint j₂ Ω₂ π₂,
      (MulAction.stabilizer P₁ x.val).map f.toMonoidHom = MulAction.stabilizer P₂ y.val)
    (δ : (arithmeticFirstProjection ρ).toMonoidHom.ker)
    (hδ : ∀ g, q (f g) = δ.val⁻¹ * q (e g) * δ.val) :
    (∀ a : (arithmeticFirstProjection π₁).toMonoidHom.ker, e a.val = f a.val) ∧
      ∃ b : (arithmeticFirstProjection π₂).toMonoidHom.ker,
        ∀ g : P₁, f g = b.val⁻¹ * e g * b.val := by
  apply markedFirst_geometric_eq_and_inner_of_interior_conjugacy
    k κ Ω₁ c₁ j₁ (j₂ ≫ c₂) η₂ e f he hf
  intro x hx _
  obtain ⟨y, hy⟩ := heD ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hfD ⟨x, hx⟩
  have hs := tameArithmeticProjection_apply_projection k κ c₂ j₂ η₂
  have hsur := firstMapOverBase_surjective π₂ ρ (tameProjection c₂ j₂ η₂) hs
    (tameProjection_surjective c₂ j₂ η₂)
  have hmark := firstMapOverBase_arithmetic π₂ ρ (tameProjection c₂ j₂ η₂) hs
  apply exists_geometric_conjugate_of_projected_inner
    (arithmeticFirstProjection π₂).toMonoidHom (arithmeticFirstProjection ρ).toMonoidHom
    (q).toMonoidHom hsur hmark e.toMonoidHom f.toMonoidHom δ hδ
    (MulAction.stabilizer P₁ x) y.val z.val hy hz
  intro b hD
  have hb : IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ (b.val • y.val)} : Set X₂) := by
    rw [firstCoverNormalizationBase_smul]
    exact y.property
  exact exists_geometric_displacement_of_tameFirst_decomposition_eq
    k κ c₂ j₂ hg (b.val • y.val) z.val hb z.property hD

end AnabelianGeometry.FiniteField
