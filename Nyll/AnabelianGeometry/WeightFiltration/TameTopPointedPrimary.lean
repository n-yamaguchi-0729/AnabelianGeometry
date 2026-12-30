module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameTopCoverPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCoverPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MatchedCoverPrimaryGaloisAction

/-! # Primary comparison using the same points on the top cover -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  {W : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
  (a : W ⟶ X) (d : W ⟶ Spec (.of E)) (ha : a ≫ j ≫ c = d ≫ Spec.algebraMap k E)
  [ConnectedSpace (Limits.pullback (Spec.algebraMap E κ) d : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E κ) d)
  (x : Spec (.of Ω) ⟶ X)

local notation "Wg" => Limits.pullback (Spec.algebraMap E κ) d
local notation "Xg" => Limits.pullback (Spec.algebraMap k κ) (j ≫ c)
local notation "pW" => Limits.pullback.snd (Spec.algebraMap E κ) d
local notation "pX" => Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "y" => z ≫ pW

variable (hy : (z ≫ Limits.pullback.snd (Spec.algebraMap E κ) d) ≫ a = x)
  (sigma sigma' : Set ℕ)

local notation "πt" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x

variable (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
  (tameArithmeticProjection k κ c j x)))

local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' πt U t
local notation "B" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' πt U

variable (e : π₁ᵉᵗ(z ≫ Limits.pullback.snd (Spec.algebraMap E κ) d) ≃ₜ*
    (TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma'
      (tameArithmeticProjection k κ c j x) U (tameProjection c j x) : Subgroup π₁ᵉᵗ(x)))
  (he : ∀ g, (e g).val = pointedFundamentalGroupHom a
    (z ≫ Limits.pullback.snd (Spec.algebraMap E κ) d) x hy g)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))

include ha he in
/-- The comparison between the original primary group of the geometric
cover and its representatives in the original tame arithmetic group. -/
def topCoverPointedPrimaryEquiv : AbelianProPQuotient ℓ (π₁ᵉᵗ(z)) ≃ₜ* AbelianProPQuotient ℓ B :=
  (geometricPrimaryArithmeticKernelEquiv E κ d z ℓ).trans
    (topCoverArithmeticPrimaryEquiv k κ E c j a d ha y x hy sigma sigma' U e he ℓ hℓ)

variable (b : Limits.pullback (Spec.algebraMap E κ) d ⟶
    Limits.pullback (Spec.algebraMap k κ) (j ≫ c))
  (hb : b ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c) =
    Limits.pullback.snd (Spec.algebraMap E κ) d ≫ a)
  (hx : (z ≫ b) ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c) = x)

include hb in
/-- The comparison sends a geometric representative through the literal
geometric cover and the original tame projection. -/
theorem topCoverPointedPrimaryEquiv_apply_mk (g : π₁ᵉᵗ(z)) :
    ∃ v : B, v.val.val = t (pointedFundamentalGroupHom pX (z ≫ b) x hx
        (fundamentalGroupHom b z g)) ∧
      topCoverPointedPrimaryEquiv k κ E c j a d ha z x hy sigma sigma' U e he ℓ hℓ
        (AbelianProPQuotient.mk ℓ _ g) = AbelianProPQuotient.mk ℓ B v := by
  let s := geometricFundamentalGroupKernelEquiv E κ W d z g
  have hs : s.val = fundamentalGroupHom pW z g := rfl
  have hsq := DFunLike.congr_fun
    (pointedFundamentalGroupHom_cover_commutes a b pW pX hb z y (z ≫ b) x rfl rfl hx hy) g
  change pointedFundamentalGroupHom pX (z ≫ b) x hx (fundamentalGroupHom b z g) =
    pointedFundamentalGroupHom a y x hy s.val at hsq
  obtain ⟨v, hv, hv'⟩ := topCoverArithmeticPrimaryEquiv_apply_mk k κ E c j a d ha y x hy
    sigma sigma' U e he ℓ hℓ s
  refine ⟨v, hv.trans (congrArg t ((he s.val).trans hsq.symm)), ?_⟩
  change topCoverArithmeticPrimaryEquiv k κ E c j a d ha y x hy sigma sigma' U e he ℓ hℓ
    (TwoPrimeSet.primaryCongr ℓ (geometricFundamentalGroupKernelEquiv E κ W d z)
      (AbelianProPQuotient.mk ℓ _ g)) = _
  rw [TwoPrimeSet.primaryCongr_apply_mk]
  exact hv'

end EtaleFundamentalGroups.Tame
