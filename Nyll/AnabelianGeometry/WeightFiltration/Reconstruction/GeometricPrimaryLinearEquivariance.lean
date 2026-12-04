/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryGaloisRepresentation
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary

/-! # Linear equivariance on the original geometric primary representatives -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v

variable {E K Ω : Type u} [Field E] [Field K] [Algebra E K] [IsSepClosure E K]
  [Field Ω] [IsSepClosed Ω]
  {U : Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U]
  (s : U ⟶ Spec (.of E)) (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E K) s)
  [ConnectedSpace (Limits.pullback (Spec.algebraMap E K) s : Scheme)] (p : ℕ) [Fact p.Prime]
  {T : Type (u + 1)} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
  (e : π₁ᵉᵗ(x) ≃ₜ* T)

local notation "τ" => TwoPrimeSet.primaryCongr p e

/-- An intertwining equation on the geometric representatives determines the
whole linear map on the canonical original tame primary quotient. -/
theorem geometricPrimaryLinear_equivariant_of_representatives
    {I : Type v} [Monoid I] (l : I →* Gal(K/E))
    {B : Type v} [AddCommGroup B] [Module ℤ_[p] B] (ρ : Representation ℤ_[p] I B)
    (A : Additive (AbelianProPQuotient p T) →ₗ[ℤ_[p]] B) (f : π₁ᵉᵗ(x) → B)
    (hA : ∀ g, A (Additive.ofMul (AbelianProPQuotient.mk p T (e g))) = f g)
    (hρ : ∀ d g, ∃ g', geometricPrimaryGaloisAut E K s x p (l d)
        (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g) = AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g' ∧
      f g' = ρ d (f g))
    (d : I) (g : π₁ᵉᵗ(x)) :
    let action := geometricPrimaryGaloisRepresentation E K s x p τ
    let a := Additive.ofMul (AbelianProPQuotient.mk p T (e g))
    A (action (l d) a) = ρ d (A a) := by
  intro action a
  obtain ⟨g', hAct, hValue⟩ := hρ d g
  let a' : Additive (AbelianProPQuotient p T) :=
    Additive.ofMul (AbelianProPQuotient.mk p T (e g'))
  have ht : action (l d) a = a' := by
    apply Additive.toMul.injective
    have ha : a.toMul = τ (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) g) :=
      (TwoPrimeSet.primaryCongr_apply_mk p e g).symm
    rw [geometricPrimaryGaloisRepresentation_toMul, ha, (τ).symm_apply_apply, hAct]
    exact TwoPrimeSet.primaryCongr_apply_mk p e g'
  have hg : A a = f g := hA g
  have hg' : A a' = f g' := hA g'
  exact (congrArg A ht).trans (hg'.trans (hValue.trans (congrArg (ρ d) hg.symm)))

end AnabelianGeometry.WeightFiltration
