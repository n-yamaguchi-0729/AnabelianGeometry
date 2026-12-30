module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameMatchedTopCoverModels

/-! # The two chosen covers over their common finite constant field -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

/-- Two pointed finite étale models over the same constant field. -/
structure MatchedFiniteStageCovers
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    {X₁ X₂ : Scheme} (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
    (N₁ : OpenSubgroup π₁ᵉᵗ(x₁)) (N₂ : OpenSubgroup π₁ᵉᵗ(x₂)) where
  /-- The arithmetic open subgroup that cuts out the common constant field. -/
  constants : OpenSubgroup Gal(κ/k)
  /-- The first original pointed cover. -/
  first :
    let E := arithmeticCoverFixedField constants
    letI : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    PointedFiniteStageCover k κ E f₁ x₁ N₁
  /-- The second original pointed cover. -/
  second :
    let E := arithmeticCoverFixedField constants
    letI : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    PointedFiniteStageCover k κ E f₂ x₂ N₂

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : X₁ ⟶ C₁) (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [QuasiCompact (j₁ ≫ c₁)] [QuasiCompact (j₂ ≫ c₂)]
  [QuasiSeparated (j₁ ≫ c₁)] [QuasiSeparated (j₂ ≫ c₂)]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
  (sigma sigma' : Set ℕ)

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

/-- Choose the two finite covers associated to the specified matching arithmetic sections. -/
noncomputable opaque matchedFiniteStageCovers
    (Φ : TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₁).toMonoidHom.ker ≃ₜ*
      TwoPrimeSet.ArithmeticQuotient sigma sigma' (π₂).toMonoidHom.ker)
    (hΦ : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (Φ g) =
      TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g)
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π₁)) :
    let V := TwoPrimeSet.abelianFirstCoverSectionOfMarked sigma sigma' π₁ π₂ Φ hΦ U
    let N₁ := TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π₁ U
      (tameProjection c₁ j₁ x₁)
    let N₂ := TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π₂ V
      (tameProjection c₂ j₂ x₂)
    MatchedFiniteStageCovers k κ (j₁ ≫ c₁) (j₂ ≫ c₂) x₁ x₂ N₁.toOpenSubgroup N₂.toOpenSubgroup := by
  intro V N₁ N₂
  apply Classical.choice
  have hmodels := exists_tameMarked_topCoverModels k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma sigma' Φ hΦ U
  obtain ⟨G, _, ⟨B₁⟩, ⟨B₂⟩⟩ := hmodels
  exact ⟨⟨G, B₁, B₂⟩⟩

end EtaleFundamentalGroups.Tame
