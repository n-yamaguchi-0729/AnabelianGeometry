/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedNativeTameKernel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueArithmeticPathLift
public import Nyll.AnabelianGeometry.WeightFiltration.RelativeMixedPointedFamily

/-! # The original arithmetic action after local specialization -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The pointed local specialization intertwines the generic action with
a lift of the specified original residue Galois element on the original
residue arithmetic mixed quotient. -/
theorem exists_closedNativeSpecializedArithmeticLift
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    [IsAlgClosure k κ] [IsSepClosure k κ] [IsGalois k κ]
    {C X V : Scheme} [IsIntegral C] [IsIntegral X] [IsIntegral V]
    [CompactSpace X] [QuasiSeparatedSpace X] [ConnectedSpace V]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : X ⟶ C) [IsOpenImmersion i]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let β := Spec.algebraMap k κ
    let fₛ := i ≫ c
    let W := pullback β fₛ
    let Z := pullback c β
    let bₛ := pullback.snd β fₛ
    let dₛ := pullback.snd c β
    let jₛ := coefficientModelMap β c i ≫ (pullbackSymmetry β c).hom
    let _ : IsIntegral Z := isIntegral_pullback_Spec_field k c β
    ∀ (j : V ⟶ Z) [IsOpenImmersion j] (J : V ≅ W), J.hom ≫ jₛ = j →
    let Λ := SeparableClosure V.functionField
    let y := V.genericExtensionMorphism Λ
    let yₛ := y ≫ J.hom
    let π := tameArithmeticProjection k κ c i (yₛ ≫ bₛ)
    let q := tameProjection dₛ j y
    let g := (tameProjection c i (yₛ ≫ bₛ)).comp
      ((fundamentalGroupHom bₛ yₛ).comp (fundamentalGroupHom J.hom y))
    ∀ (σ : Gal(κ/k)) (Fₛ : V ≅ V),
      Fₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ fₛ σ).hom →
    ∀ {U O D : Scheme} [ConnectedSpace U] [ConnectedSpace O]
      (a : U ⟶ O) (b : V ⟶ O) (j₀ : O ⟶ D)
      (Fη : U ≅ U) (F₀ : O ≅ O) (F : D ≅ D),
      Fη.hom ≫ a = a ≫ F₀.hom → Fₛ.hom ≫ b = b ≫ F₀.hom →
      F₀.hom ≫ j₀ = j₀ ≫ F.hom →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
      (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
      (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (_tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y),
      Function.Surjective ((fundamentalGroupHom j₀ (y ≫ b)).comp (fundamentalGroupHom b y)) →
      Function.Surjective
        (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom b y)) →
    let G := π₁ᵗ(dₛ, j, y)
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ j₀) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) →
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom j₀ (y ≫ b) v)) →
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
    ∃ (e : G ≃ₜ* π.ker), (∀ v, (e (q v) : π₁ᵗ(c, i, yₛ ≫ bₛ)) = g v) ∧
      let E := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
      let dη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
      ∃ z : ArithmeticQuotient sigma π.ker, arithmeticProjection sigma π z = σ⁻¹ ∧
        ∀ v, E (sp (MixedAbelianProSigma.congr sigma dη v)) =
          MulAut.conjNormal z (E (sp v)) := by
  intro β fₛ W Z bₛ dₛ jₛ hZ j hJOpen J hj Λ y yₛ π q g σ Fₛ hFs
    U O D hU hO a b j₀ Fη F₀ F hη hs hp Ω hΩ hΩSep x t tη tₛ hProper hPrimeTo G
    r rₚ hr hPrimary sigma u hu hAb hUnique sp hsp
  have : IsIntegral W := originalGeometricOpen_isIntegral k κ c i
  obtain ⟨hAlg, hSep, y', hyy', e, hy', he'⟩ :=
    exists_closedNativeTameKernel_of_openComparison k κ c i p j J hj
  subst y'
  have he (v : π₁ᵉᵗ(y)) : (e (q v) : π₁ᵗ(c, i, yₛ ≫ bₛ)) = g v := he' v
  obtain ⟨z, hz, hZAction⟩ :=
    exists_finiteResidue_tameArithmeticLift_of_coefficientSquare k κ c i J y hy' σ Fₛ hFs tₛ
  obtain ⟨w, hw, hW⟩ :=
    exists_closedArithmeticLift_intertwining_mixedSpecialization a b j₀ Fη Fₛ F₀ F
      hη hs hp x y t tη tₛ π q e g he z hZAction p hProper hPrimeTo
      r hr rₚ hPrimary sigma u hu hAb hUnique sp hsp
  exact ⟨e, he, w, hw.trans hz, hW⟩

end AnabelianGeometry.WeightFiltration
