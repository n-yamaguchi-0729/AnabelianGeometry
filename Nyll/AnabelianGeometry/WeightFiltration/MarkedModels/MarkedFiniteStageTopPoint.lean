module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameTopGeometricChartAligned

/-! # The marked point and deck identification of one geometric top cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

/-- The lift of the marked point and its finite deck coordinate on one cover. -/
structure MarkedFiniteStageTopPoint
    (Ω : Type) [Field Ω] [IsSepClosed Ω] {W X : Scheme} [IsIntegral X]
    [IsNormalIntegral X] [IsLocallyNoetherian X]
    (Y : FiniteEtale X) (q : Y.left ⟶ W)
    (y : Spec (.of Ω) ⟶ W) (x : Spec (.of Ω) ⟶ X)
    {D : Type*} [Group D] (deckProjection : π₁ᵉᵗ(x) →* D) where
  /-- The marked geometric lift. -/
  point : Spec (.of Ω) ⟶ Y.left
  /-- The lift projects to the chosen arithmetic point. -/
  overArithmetic : point ≫ q = y
  /-- The lift lies over the chosen geometric point. -/
  overGeometric : point ≫ Y.hom = x
  /-- The geometric cover is Galois. -/
  galois : IsGalois Y
  /-- The identification with the Galois group of the literal function fields. -/
  deck :
    letI : IsGalois Y := galois
    letI : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
    letI : Algebra X.functionField Y.left.functionField := finiteEtaleFunctionFieldAlgebra Y
    D ≃* Gal(Y.left.functionField/X.functionField)
  /-- The deck identification uses the action at the original marked point. -/
  deckFormula :
    letI : IsGalois Y := galois
    letI : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
    letI : Algebra X.functionField Y.left.functionField := finiteEtaleFunctionFieldAlgebra Y
    ∀ g : π₁ᵉᵗ(x), deck (deckProjection g) =
      finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom x Y galois
        ((fiberObjEquivHom x Y).symm (Over.homMk point overGeometric)) g

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ] [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsNormalIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  (x : Spec (.of Ω) ⟶ X) (sigma sigma' : Set ℕ)
  (U : OpenNormalSubgroup
    (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' (tameArithmeticProjection k κ c j x)))

local notation "φ" => Spec.algebraMap k κ
local notation "ψ" => Spec.algebraMap E κ
local notation "f" => j ≫ c
local notation "π" => tameArithmeticProjection k κ c j x
local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U
  (tameProjection c j x)

/-- Choose the actual marked lift and its deck coordinate for the fixed cover. -/
noncomputable opaque markedFiniteStageTopPoint
    (M : PointedFiniteStageCover k κ E f x (N).toOpenSubgroup)
    (xg : Spec (.of Ω) ⟶ pullback φ f)
    (hxg : xg ≫ pullback.snd φ f = x)
    (hκ : xg ≫ pullback.fst φ f = ξ κ Ω)
    (hbase : x ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) :
    let Y := FiniteEtale.mk (finiteStageGeometricCoverMap k κ E f M.cover)
    MarkedFiniteStageTopPoint Ω Y
      (pullback.snd ψ (M.cover.hom ≫ pullback.fst (Spec.algebraMap k E) f))
      M.point xg (pointedTopCoverDeckProjection k κ c j xg x hxg sigma sigma' U).toMonoidHom := by
  intro Y
  apply Classical.choice
  obtain ⟨z, hz, hp, hY, d, hd⟩ :=
    exists_topGeometricChart_of_alignedPointedModel k κ E c j x sigma sigma' U M
      xg hxg hκ hbase halign
  exact ⟨⟨z, hz, hp, hY, d, hd⟩⟩

end EtaleFundamentalGroups.Tame
