module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Tame.MatchedBoundaryDeckWitnesses
public import Nyll.AnabelianGeometry.WeightFiltration.TameTopDeckPointing

/-! # Matched deck actions at prescribed finite étale cover points -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups SchemeTheory ProCGroups ProCGroups.ProC
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame


/-- The same two pointed inverse deck actions intertwine the fixed primary
comparison. The witnesses retain their actual finite étale pullbacks. -/
@[expose] def PointedPrimaryDeckComparison
    {Y₁ Y₂ : Scheme} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] {D₁ D₂ : Type*}
    (ℓ : ℕ) [Fact ℓ.Prime] (z₁ : Spec (.of Ω₁) ⟶ Y₁) (z₂ : Spec (.of Ω₂) ⟶ Y₂)
    (δ : D₁ → D₂) (inv₁ : D₁ → (Y₁ ⟶ Y₁)) (inv₂ : D₂ → (Y₂ ⟶ Y₂))
    (A : AbelianProPQuotient ℓ (π₁ᵉᵗ(z₁)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(z₂))) : Prop :=
  ∀ d : D₁, ∃ (s₁ : FiniteEtale.pullback (inv₁ d) ⋙ fiber z₁ ≅ fiber z₁)
    (s₂ : FiniteEtale.pullback (inv₂ (δ d)) ⋙ fiber z₂ ≅ fiber z₂),
    ∀ a, A (AbelianProPQuotient.map ℓ
      (autHomOfCompIso (FiniteEtale.pullback (inv₁ d)) s₁) a) =
        AbelianProPQuotient.map ℓ
          (autHomOfCompIso (FiniteEtale.pullback (inv₂ (δ d))) s₂) (A a)

variable {X₁ X₂ : Scheme} [IsIntegral X₁] [IsIntegral X₂]
  [IsNormalIntegral X₁] [IsNormalIntegral X₂] [IsLocallyNoetherian X₁] [IsLocallyNoetherian X₂]
  [ConnectedSpace X₁] [ConnectedSpace X₂]
  (Y₁ : FiniteEtale X₁) (hY₁ : IsGalois Y₁) (Y₂ : FiniteEtale X₂) (hY₂ : IsGalois Y₂)
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (z₁ : Spec (.of Ω₁) ⟶ Y₁.left) (z₂ : Spec (.of Ω₂) ⟶ Y₂.left)
  (sigma sigma' : Set ℕ)
  {P₁ P₂ : Type*} [Group P₁] [TopologicalSpace P₁] [IsTopologicalGroup P₁] [T2Space P₁]
  [TotallyDisconnectedSpace P₁] [Group P₂] [TopologicalSpace P₂] [IsTopologicalGroup P₂]
  [T2Space P₂] [TotallyDisconnectedSpace P₂]
  {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] [TopologicalSpace Γ₁] [TopologicalSpace Γ₂]
  (π₁ : P₁ →ₜ* Γ₁) (π₂ : P₂ →ₜ* Γ₂)
  [CompactSpace π₁.toMonoidHom.ker] [CompactSpace π₂.toMonoidHom.ker]
  (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π₁))
  (V : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π₂))
  (f₁ : π₁ᵉᵗ(z₁ ≫ Y₁.hom) →* π₁.toMonoidHom.ker)
  (f₂ : π₁ᵉᵗ(z₂ ≫ Y₂.hom) →* π₂.toMonoidHom.ker)
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "D₁" => TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π₁ U
local notation "D₂" => TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π₂ V
local notation "R₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)
local notation "R₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)
local notation "B₁" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' π₁ U
local notation "B₂" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' π₂ V
local notation "L₁" => AbelianProPQuotient ℓ (π₁ᵉᵗ(z₁))
local notation "L₂" => AbelianProPQuotient ℓ (π₁ᵉᵗ(z₂))
local notation "q₁" => TwoPrimeSet.abelianFirstTopDeckClass sigma sigma' π₁ U
local notation "q₂" => TwoPrimeSet.abelianFirstTopDeckClass sigma sigma' π₂ V
local notation "a₁" => TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π₁ U ℓ
local notation "a₂" => TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π₂ V ℓ

/-- Lift corresponding deck labels at the specified geometric points and intertwine the
resulting primary actions. -/
theorem exists_matchedPointedDeckActions
    (δ : D₁ ≃* D₂) (J₁ : L₁ ≃ₜ* AbelianProPQuotient ℓ B₁)
    (J₂ : L₂ ≃ₜ* AbelianProPQuotient ℓ B₂)
    (hJ₁ : ∀ u : π₁ᵉᵗ(z₁), ∃ v : B₁, v.val = f₁ (fundamentalGroupHom Y₁.hom z₁ u) ∧
      J₁ (AbelianProPQuotient.mk ℓ _ u) = AbelianProPQuotient.mk ℓ B₁ v)
    (hJ₂ : ∀ u : π₁ᵉᵗ(z₂), ∃ v : B₂, v.val = f₂ (fundamentalGroupHom Y₂.hom z₂ u) ∧
      J₂ (AbelianProPQuotient.mk ℓ _ u) = AbelianProPQuotient.mk ℓ B₂ v)
    (hf₁ : Function.Surjective (fun g : π₁ᵉᵗ(z₁ ≫ Y₁.hom) => q₁ (f₁ g)))
    (hf₂ : Function.Surjective (fun g : π₁ᵉᵗ(z₂ ≫ Y₂.hom) => q₂ (f₂ g))) :
    let : IsGalois Y₁ := hY₁
    let : IsGalois Y₂ := hY₂
    let : IsIntegral Y₁.left := isIntegral_left_of_isConnected_finiteEtale Y₁
    let : IsIntegral Y₂.left := isIntegral_left_of_isConnected_finiteEtale Y₂
    let : Algebra X₁.functionField Y₁.left.functionField := finiteEtaleFunctionFieldAlgebra Y₁
    let : Algebra X₂.functionField Y₂.left.functionField := finiteEtaleFunctionFieldAlgebra Y₂
    ∀ (d₁ : D₁ ≃* Gal(Y₁.left.functionField/X₁.functionField))
      (d₂ : D₂ ≃* Gal(Y₂.left.functionField/X₂.functionField))
      (_hd₁ : ∀ g, d₁ (q₁ (f₁ g)) = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (X := X₁)
        (z₁ ≫ Y₁.hom) Y₁ hY₁ (liftedFiberPoint Y₁ z₁) g)
      (_hd₂ : ∀ g, d₂ (q₂ (f₂ g)) = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (X := X₂)
        (z₂ ≫ Y₂.hom) Y₂ hY₂ (liftedFiberPoint Y₂ z₂) g),
      let inv₁ := fun d : D₁ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₁ hY₁).symm (d₁ d)).unop.asIso.inv.left
      let inv₂ := fun d : D₂ =>
        ((finiteEtaleAutOpFunctionFieldMulEquiv Y₂ hY₂).symm (d₂ d)).unop.asIso.inv.left
      ∀ (e : L₁ ≃ₜ* L₂) (_he : ∀ (r : R₁) (r' : R₂), δ (q₁ r) = q₂ r' →
        ∀ (u : L₁ → L₁) (u' : L₂ → L₂),
          (∀ x, J₁ (u x) = a₁ r.val (J₁ x)) → (∀ x, J₂ (u' x) = a₂ r'.val (J₂ x)) →
          ∀ x, e (u x) = u' (e x)),
        PointedPrimaryDeckComparison ℓ z₁ z₂ δ inv₁ inv₂ e := by
  intro g₁ g₂ i₁ i₂ alg₁ alg₂ d₁ d₂ hd₁ hd₂ inv₁ inv₂ e he
  let S₁ (d : D₁) := FiniteEtale.pullback (inv₁ d) ⋙ fiber z₁ ≅ fiber z₁
  let S₂ (d : D₂) := FiniteEtale.pullback (inv₂ d) ⋙ fiber z₂ ≅ fiber z₂
  let act₁ (d : D₁) (s : S₁ d) (x : L₁) := AbelianProPQuotient.map ℓ
    (autHomOfCompIso (FiniteEtale.pullback (inv₁ d)) s) x
  let act₂ (d : D₂) (s : S₂ d) (x : L₂) := AbelianProPQuotient.map ℓ
    (autHomOfCompIso (FiniteEtale.pullback (inv₂ d)) s) x
  let check₁ (r : R₁) (u : L₁ → L₁) := ∀ x, J₁ (u x) = a₁ r.val (J₁ x)
  let check₂ (r : R₂) (u : L₂ → L₂) := ∀ x, J₂ (u x) = a₂ r.val (J₂ x)
  exact exists_intertwined_label_actions δ q₁ q₂ S₁ S₂ act₁ act₂ check₁ check₂ e
    (exists_pointedTopDeckAction_at_class (X := X₁) Y₁ hY₁ z₁
      sigma sigma' π₁ U f₁ ℓ J₁ hJ₁ hf₁ d₁ hd₁)
    (exists_pointedTopDeckAction_at_class (X := X₂) Y₂ hY₂ z₂
      sigma sigma' π₂ V f₂ ℓ J₂ hJ₂ hf₂ d₂ hd₂) he

end EtaleFundamentalGroups.Tame
