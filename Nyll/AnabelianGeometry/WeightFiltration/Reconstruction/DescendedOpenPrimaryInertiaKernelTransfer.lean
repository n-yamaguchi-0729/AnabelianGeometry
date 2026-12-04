/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenInertiaRepresentatives
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.InertiaQuotientFunctoriality

/-! # The boundary kernel under the canonical tame primary comparison -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v

variable {E K Ω : Type u} [Field E] [Field K] [Algebra E K] [IsSepClosure E K] [CharZero K]
  [Field Ω] [IsSepClosed Ω]
  {U C : Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U]
  (s : U ⟶ Spec (.of E)) (c : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
  [IsIntegral (Limits.pullback (Spec.algebraMap E K) s)] [IsIntegral C]
  (j : Limits.pullback (Spec.algebraMap E K) s ⟶ C) [IsOpenImmersion j]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E K) s) (p : ℕ) [Fact p.Prime]

local notation "Q" => AbelianProPQuotient p (π₁ᵉᵗ(x))
local notation "T" => π₁ᵗ(c, j, x)
local notation "P" => AbelianProPQuotient p T
local notation "eqv" => tameProjectionEquivOfCharZero c j x
local notation "τ" => TwoPrimeSet.primaryCongr p eqv

/-- A vanishing boundary kernel for the literal étale representation also
vanishes for the tame action obtained by the canonical comparison. -/
theorem descendedOpen_geometricPrimary_tameBoundaryKernel
    {I : Type v} [Monoid I] (l : I →* Gal(K/E)) :
    let ρ := (geometricPrimaryGaloisRepresentation E K s x p (ContinuousMulEquiv.refl Q)).comp l
    let ρ' := (geometricPrimaryGaloisRepresentation E K s x p τ).comp l
    let op := (fundamentalGroupHom j x).comp (ContinuousMonoidHom.toContinuousMonoidHom (eqv).symm)
    LinearMap.ker (AbelianProPQuotient.mapLinear p (π₁ᵉᵗ(x)) (fundamentalGroupHom j x)) ≤
      LinearMap.ker (inertiaTorsionFreeProjection p ρ) →
    LinearMap.ker (AbelianProPQuotient.mapLinear p T op) ≤
      LinearMap.ker (inertiaTorsionFreeProjection p ρ') := by
  intro ρ ρ' op h a ha
  let f : Additive Q →ₗ[ℤ_[p]] Additive P := continuousHom_padicLinearMap p
    (AbelianProPQuotient.hasOpenNormalBasisInClass p (π₁ᵉᵗ(x)))
    (AbelianProPQuotient.hasOpenNormalBasisInClass p T)
    (ContinuousMonoidHom.toContinuousMonoidHom τ)
  have hBij : Function.Bijective f := (τ).bijective
  let e := LinearEquiv.ofBijective f hBij
  have he (a : Additive Q) : (e a).toMul = τ a.toMul := rfl
  have hAct (d : I) (z : Additive Q) : e (ρ d z) = ρ' d (e z) := by
    apply Additive.toMul.injective
    rw [he]
    have hρ := geometricPrimaryGaloisRepresentation_toMul E K s x p
      (ContinuousMulEquiv.refl Q) (l d) z
    have hρ' := geometricPrimaryGaloisRepresentation_toMul E K s x p τ (l d) (e z)
    change (ρ d z).toMul = geometricPrimaryGaloisAut E K s x p (l d) z.toMul at hρ
    change (ρ' d (e z)).toMul = τ (geometricPrimaryGaloisAut E K s x p (l d)
      ((τ).symm ((e z).toMul))) at hρ'
    rw [hρ, hρ', he, (τ).symm_apply_apply]
  obtain ⟨g, hg⟩ := AbelianProPQuotient.surjective_mk p T a.toMul
  obtain ⟨g₀, rfl⟩ := (eqv).surjective g
  let z : Additive Q := Additive.ofMul (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g₀)
  have hz : e z = a := by
    apply Additive.toMul.injective
    rw [he]
    exact (TwoPrimeSet.primaryCongr_apply_mk p eqv g₀).trans hg
  have hzero : AbelianProPQuotient.mapLinear p T op (e z) = 0 := by
    rw [hz]
    exact LinearMap.mem_ker.mp ha
  change Additive.ofMul (AbelianProPQuotient.map p op (e z).toMul) = 0 at hzero
  rw [he] at hzero
  change Additive.ofMul (AbelianProPQuotient.map p op
    (τ (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g₀))) = 0 at hzero
  rw [TwoPrimeSet.primaryCongr_apply_mk, AbelianProPQuotient.map_apply_mk] at hzero
  have hop : op (eqv g₀) = fundamentalGroupHom j x g₀ := by
    change fundamentalGroupHom j x ((eqv).symm (eqv g₀)) = _
    rw [(eqv).symm_apply_apply]
  rw [hop] at hzero
  have hk : z ∈ LinearMap.ker
      (AbelianProPQuotient.mapLinear p (π₁ᵉᵗ(x)) (fundamentalGroupHom j x)) := by
    apply LinearMap.mem_ker.mpr
    change Additive.ofMul (AbelianProPQuotient.map p (fundamentalGroupHom j x)
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g₀)) = 0
    rw [AbelianProPQuotient.map_apply_mk]
    exact hzero
  have ht := h hk
  rw [LinearMap.mem_ker] at ht ⊢
  rw [← hz]
  exact (inertiaTorsionFreeProjection_eq_zero_of_equivariantEquiv p ρ ρ' e hAct z).mpr ht

end AnabelianGeometry.WeightFiltration
