/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedResidueCoefficientSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization

/-! # Exact arithmetic labels after mixed specialization at a marked closed point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- At the closed point selected by the original marking, the residue lift of
the mixed specialization intertwines the generic action and has its specified
arithmetic label. -/
theorem nonempty_closedMixedFibreArithmeticLift_of_markedCoefficientSquare
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    {B Y V : Scheme} [IsIntegral B] [IsIntegral Y] [ConnectedSpace V]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : B ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (i : Y ⟶ B) [IsOpenImmersion i] :
    let fₛ := i ≫ c
    let β := Spec.algebraMap k κ
    let W := pullback β fₛ
    let bₛ := pullback.snd β fₛ
    ∀ [IsIntegral W] (J : V ≅ W) (M : TameGenericMarking k κ fₛ),
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra W.functionField Λ := M.fieldAlgebra
    ∀ (y : Spec (.of Λ) ⟶ V),
    let yₛ := y ≫ J.hom
    yₛ = (W : Scheme).genericExtensionMorphism Λ →
    ∀ (σ : Gal(κ/k)) (Fₛ : V ≅ V),
    Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ fₛ σ).hom →
    let P := π₁ᵗ(c, i, yₛ ≫ bₛ)
    let π := tameArithmeticProjection k κ c i (yₛ ≫ bₛ)
    let g := (tameProjection c i (yₛ ≫ bₛ)).comp
      ((fundamentalGroupHom bₛ yₛ).comp (fundamentalGroupHom J.hom y))
    ∀ {U O D : Scheme} [ConnectedSpace U] [ConnectedSpace O]
      (a : U ⟶ O) (b : V ⟶ O) (j : O ⟶ D)
      (Fη : U ≅ U) (F₀ : O ≅ O) (F : D ≅ D),
      Fη.hom ≫ a = a ≫ F₀.hom → Fₛ.hom ≫ b = b ≫ F₀.hom → F₀.hom ≫ j = j ≫ F.hom →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
      (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
      (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (_tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y),
    ∀ {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      (q : π₁ᵉᵗ(y) →ₜ* G) (d : G ≃ₜ* π.ker), (∀ v, (d (q v) : P) = g v) →
    ∀ (p : ℕ) [Fact p.Prime],
    Function.Surjective ((fundamentalGroupHom j (y ≫ b)).comp (fundamentalGroupHom b y)) →
    Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom b y)) →
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ j) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom j (y ≫ b) v)) →
    ∀ (sigma : Set ℕ) (u : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma),
      u.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q →
      (TopologicalAbelianization.mkₜ _).comp u =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r →
      (∀ u' : π₁ᵉᵗ(y ≫ b) →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma,
        (u'.comp (fundamentalGroupHom b y) = (MixedAbelianProSigma.mk sigma).comp q ∧
          (TopologicalAbelianization.mkₜ _).comp u' =
            (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp r) → u' = u) →
    ∀ (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma),
      (∀ v, sp (MixedAbelianProSigma.mk sigma v) =
        u (t.conjAut (fundamentalGroupHom a x v))) →
    let dη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
    Nonempty (ClosedMixedFibreArithmeticLift sigma π q g sp dη σ⁻¹) := by
  intro fₛ β W bₛ hW J M Λ hField y yₛ hy σ Fₛ hFₛ P π g
    U O D hU hO a b j Fη F₀ F hη hs h₀ Ω hΩ hSepΩ x t tη tₛ
    G hG hTop hGroup hCompact hT2 hTD q d hd p hp hProper hPrimeTo r rₚ hr hPrimary
    sigma u hu hAb hUnique sp hsp dη
  obtain ⟨z, hz, hAction⟩ :=
    exists_residue_tameArithmeticLift_of_markedCoefficientSquare k κ c i J M y hy σ Fₛ hFₛ tₛ
  obtain ⟨z', hz', hIntertwines⟩ :=
    exists_closedArithmeticLift_intertwining_mixedSpecialization a b j Fη Fₛ F₀ F
      hη hs h₀ x y t tη tₛ π q d g hd z hAction p hProper hPrimeTo
      r hr rₚ hPrimary sigma u hu hAb hUnique sp hsp
  exact ⟨⟨d, hd, z', hz'.trans hz, hIntertwines⟩⟩

end AnabelianGeometry.WeightFiltration
