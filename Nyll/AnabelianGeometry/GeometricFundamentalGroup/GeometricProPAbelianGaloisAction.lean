/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianAbelianAction
public import Nyll.ProCGroups.Abelian.MaximalProPAbelianization

/-!
# Galois action on the actual geometric pro-p abelianization

The original action on the full geometric abelianization descends along its
primary residual quotient. The canonical comparison to the abelianization of
the geometric pro-p group retains that action and computes it on every
representative of the original arithmetic metabelian quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactGaloisActionKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (p : ℕ) [Fact p.Prime]

local notation "Δ" => Aut (fiber xi)
local notation "R" => proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Π" => (Δ ⧸ R)
local notation "π" => ContinuousMonoidHom.quotientMk R
local notation "q" => arithmeticFundamentalGroupHom k κ f
  (xi ≫ Limits.pullback.snd (specMap k κ) f)

/-- The original action of one Galois element on the actual geometric pro-p
abelianization, transported along the canonical primary comparison. -/
noncomputable def geometricProPAbelianGaloisContinuousAut (σ : κ ≃ₐ[k] κ) :
    TopologicalAbelianization Π ≃ₜ* TopologicalAbelianization Π :=
  let hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) (π).toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation p)
      (FiniteGroupClass.pGroup_hereditary p)
  let e := maximalProPAbelianizationEquiv p (π) hπ
  (e.symm.trans (residualQuotientContinuousMulEquiv
    (FiniteGroupClass.pGroup_hereditary p)
    (geometricAbelianGaloisContinuousAut k κ X f xi σ))).trans e

/-- The full geometric abelianization map intertwines the two actual actions. -/
theorem geometricProPAbelianGaloisContinuousAut_map
    (σ : κ ≃ₐ[k] κ) (a : TopologicalAbelianization Δ) :
    geometricProPAbelianGaloisContinuousAut k κ X f xi p σ
        (TopologicalAbelianization.map (π) a) =
      TopologicalAbelianization.map (π) (geometricAbelianGaloisAction k κ X f xi σ a) := by
  let hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) (π).toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation p)
      (FiniteGroupClass.pGroup_hereditary p)
  let e := maximalProPAbelianizationEquiv p (π) hπ
  let r := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
    (TopologicalAbelianization Δ))
  have he (b : TopologicalAbelianization Δ) :
      e (r b) = TopologicalAbelianization.map (π) b := by
    obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk Δ b
    exact maximalProPAbelianizationEquiv_apply_mk p (π) hπ g
  rw [← he a, ← he (geometricAbelianGaloisAction k κ X f xi σ a)]
  change e (residualQuotientContinuousMulEquiv
      (FiniteGroupClass.pGroup_hereditary p)
      (geometricAbelianGaloisContinuousAut k κ X f xi σ) (e.symm (e (r a)))) = _
  rw [e.symm_apply_apply, residualQuotientContinuousMulEquiv_apply_mk]
  rfl

/-- The original Galois action on the actual geometric pro-p abelianization. -/
noncomputable def geometricProPAbelianGaloisAction :
    (κ ≃ₐ[k] κ) →* MulAut (TopologicalAbelianization Π) where
  toFun σ := (geometricProPAbelianGaloisContinuousAut k κ X f xi p σ).toMulEquiv
  map_one' := by
    apply MulEquiv.ext
    intro a
    obtain ⟨b, rfl⟩ := TopologicalAbelianization.surjective_mk Π a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R b
    change geometricProPAbelianGaloisContinuousAut k κ X f xi p 1
      (TopologicalAbelianization.map (π) (TopologicalAbelianization.mk Δ g)) = _
    rw [geometricProPAbelianGaloisContinuousAut_map, map_one]
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro a
    obtain ⟨b, rfl⟩ := TopologicalAbelianization.surjective_mk Π a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R b
    let z := TopologicalAbelianization.map (π) (TopologicalAbelianization.mk Δ g)
    change geometricProPAbelianGaloisContinuousAut k κ X f xi p (σ * τ) z =
      geometricProPAbelianGaloisContinuousAut k κ X f xi p σ
        (geometricProPAbelianGaloisContinuousAut k κ X f xi p τ z)
    dsimp only [z]
    rw [geometricProPAbelianGaloisContinuousAut_map,
      geometricProPAbelianGaloisContinuousAut_map,
      geometricProPAbelianGaloisContinuousAut_map, map_mul]
    rfl

/-- The actual quotient projection is equivariant for the Galois actions. -/
theorem geometricProPAbelianGaloisAction_map
    (σ : κ ≃ₐ[k] κ) (a : TopologicalAbelianization Δ) :
    geometricProPAbelianGaloisAction k κ X f xi p σ
        (TopologicalAbelianization.map (π) a) =
      TopologicalAbelianization.map (π) (geometricAbelianGaloisAction k κ X f xi σ a) :=
  geometricProPAbelianGaloisContinuousAut_map k κ X f xi p σ a

/-- Conjugation by an original arithmetic lift induces the descended Galois
action through the actual geometric metabelian abelianization. -/
theorem geometricProPAbelianGaloisAction_projection
    (γ : ArithmeticProPMetabelianQuotient p (q)) (z : MaxSolvQuot Π 2) :
    geometricProPAbelianGaloisAction k κ X f xi p
        (arithmeticProPMetabelianProjection p (q) γ) (metabelianAbelianProjection Π z) =
      metabelianAbelianProjection Π
        (geometricProPMetabelianConjugation k κ X f xi p γ z) := by
  obtain ⟨w, rfl⟩ := continuousToMaxSolvQuot_surjective Π 2 z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R w
  change geometricProPAbelianGaloisAction k κ X f xi p
      (arithmeticProPMetabelianProjection p (q) γ)
      (TopologicalAbelianization.map (π) (TopologicalAbelianization.mk Δ g)) =
    metabelianAbelianProjection Π
      (geometricProPMetabelianConjugation k κ X f xi p γ (proPMetabelianMk p Δ g))
  rw [geometricProPAbelianGaloisAction_map]
  exact (geometricProPMetabelianConjugation_abelian_apply_mk k κ X f xi p γ g).symm

end AnabelianGeometry.GeometricFundamentalGroup
