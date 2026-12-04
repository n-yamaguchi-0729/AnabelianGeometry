/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryGaloisRepresentation

/-! # Primary inertia representatives under the tame comparison -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

variable {E K Ω : Type} [Field E] [Field K] [Algebra E K] [IsSepClosure E K] [CharZero K]
  [Field Ω] [IsSepClosed Ω]
  {U C : Scheme} [CompactSpace U] [QuasiSeparatedSpace U]
  (s : U ⟶ Spec (.of E)) (c : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
  [IsIntegral (Limits.pullback (Spec.algebraMap E K) s)] [IsIntegral C]
  (j : Limits.pullback (Spec.algebraMap E K) s ⟶ C) [IsOpenImmersion j]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E K) s) (p : ℕ) [Fact p.Prime]

local notation "T" => π₁ᵗ(c, j, x)
local notation "eqv" => tameProjectionEquivOfCharZero c j x
local notation "τ" => TwoPrimeSet.primaryCongr p eqv

/-- The canonical tame comparison carries the action on the original étale
representative to the action on the corresponding tame representative. -/
theorem descendedOpen_geometricPrimaryRepresentation_mk
    (σ : Gal(K/E)) (g g' : π₁ᵉᵗ(x))
    (h : geometricPrimaryGaloisAut E K s x p σ (AbelianProPQuotient.mk p _ g) =
      AbelianProPQuotient.mk p _ g') :
    geometricPrimaryGaloisRepresentation E K s x p τ σ
      (Additive.ofMul (AbelianProPQuotient.mk p T (eqv g))) =
        Additive.ofMul (AbelianProPQuotient.mk p T (eqv g')) := by
  apply Additive.toMul.injective
  rw [geometricPrimaryGaloisRepresentation_toMul]
  change τ (geometricPrimaryGaloisAut E K s x p σ ((τ).symm
    (AbelianProPQuotient.mk p T (eqv g)))) = AbelianProPQuotient.mk p T (eqv g')
  rw [← TwoPrimeSet.primaryCongr_apply_mk p eqv g, (τ).symm_apply_apply, h,
    TwoPrimeSet.primaryCongr_apply_mk]

omit [IsSepClosure E K] [CompactSpace U] [QuasiSeparatedSpace U] in
/-- The kernel of the proper projection on the tame primary quotient is
transported to the kernel of the proper projection on the étale quotient. -/
theorem descendedOpen_geometricPrimary_properProjection_eq_zero
    (a : Additive (AbelianProPQuotient p T)) :
    let i := fundamentalGroupHom j x
    let toEtale := ContinuousMonoidHom.toContinuousMonoidHom (eqv).symm
    AbelianProPQuotient.mapLinear p (π₁ᵉᵗ(x)) i (Additive.ofMul ((τ).symm a.toMul)) = 0 ↔
      AbelianProPQuotient.mapLinear p T (i.comp toEtale) a = 0 := by
  intro i toEtale
  obtain ⟨g, hg⟩ := AbelianProPQuotient.surjective_mk p T a.toMul
  obtain ⟨g₀, rfl⟩ := (eqv).surjective g
  have ha : a = Additive.ofMul (AbelianProPQuotient.mk p T (eqv g₀)) :=
    Additive.toMul.injective hg.symm
  subst a
  change Additive.ofMul (AbelianProPQuotient.map p i
      ((τ).symm (AbelianProPQuotient.mk p T (eqv g₀)))) = 0 ↔
    Additive.ofMul (AbelianProPQuotient.map p (i.comp toEtale)
      (AbelianProPQuotient.mk p T (eqv g₀))) = 0
  have hs : (τ).symm (AbelianProPQuotient.mk p T (eqv g₀)) =
      AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g₀ :=
    ((τ).symm_apply_eq).mpr (TwoPrimeSet.primaryCongr_apply_mk p eqv g₀).symm
  simp only [hs, AbelianProPQuotient.map_apply_mk]
  change Additive.ofMul (AbelianProPQuotient.mk p (π₁ᵉᵗ(x ≫ j)) (i g₀)) = 0 ↔
    Additive.ofMul (AbelianProPQuotient.mk p (π₁ᵉᵗ(x ≫ j)) (i ((eqv).symm (eqv g₀)))) = 0
  rw [(eqv).symm_apply_apply]


end AnabelianGeometry.WeightFiltration
