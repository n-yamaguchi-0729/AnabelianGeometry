/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.SinglePunctureArithmeticTate
public import Nyll.ProCGroups.Abelian.FullTateCoprimeIsogenies

/-! # Coprime isogenies and the geometric abelianizations of punctured curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra GoodReductionJacobian
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The two given point maps of degrees two and three give an equivariant
isomorphism on the original full geometric abelianizations of the
once-punctured curves. Each map acts on torsion of order prime to its degree. -/
theorem exists_singlePuncture_geometricAbelianEquiv_of_coprimeIsogenies
    (k K : Type) [Field k] [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [IsSepClosure k K]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral U₁] [CompactSpace U₁] [QuasiSeparatedSpace U₁]
    [IsIntegral U₂] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂]
    (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
    (D₁ : RelativePic0Designation k c₁) (D₂ : RelativePic0Designation k c₂)
    (hD₁ : RepresentsRelSubPic c₁ ε₁ (algEquivZeroCut c₁ ε₁) D₁)
    (hD₂ : RepresentsRelSubPic c₂ ε₂ (algEquivZeroCut c₂ ε₂) D₂)
    [Smooth D₁.toBase] [IsProper D₁.toBase] [GeometricallyConnected D₁.toBase]
    [Smooth D₂.toBase] [IsProper D₂.toBase] [GeometricallyConnected D₂.toBase]
    (j₁ : U₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂]
    (hBoundary₁ : (Set.range j₁)ᶜ = ({ε₁.val (IsLocalRing.closedPoint k)} : Set C₁))
    (hBoundary₂ : (Set.range j₂)ᶜ = ({ε₂.val (IsLocalRing.closedPoint k)} : Set C₂)) :
    let β := Spec.algebraMap k K
    let V₁ := pullback β (j₁ ≫ c₁)
    let V₂ := pullback β (j₂ ≫ c₂)
    let : IsIntegral V₁ := originalGeometricOpen_isIntegral k K c₁ j₁
    let : IsIntegral V₂ := originalGeometricOpen_isIntegral k K c₂ j₂
    let G₁ := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c₁ ε₁) hD₁
    let G₂ := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c₂ ε₂) hD₂
    let hc₁ : G₁.IsCommutative :=
      RepresentsRelSubPic.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c₁ ε₁) hD₁
    let hc₂ : G₂.IsCommutative :=
      RepresentsRelSubPic.relativeGroupLaw_isCommutative (P := algEquivZeroGroupCut c₂ ε₂) hD₂
    let M₁ := G₁.AlgPoints hc₁ K
    let M₂ := G₂.AlgPoints hc₂ K
    ∀ (f₂ f₃ : M₁ →+ M₂),
      Function.Surjective f₂ → Function.Surjective f₃ →
      (∀ x, f₂ x = 0 → (2 : ℕ) • x = 0) → (∀ x, f₃ x = 0 → (3 : ℕ) • x = 0) →
      (∀ (σ : Gal(K/k)) (x : M₁), f₂ (σ • x) = σ • f₂ x) →
      (∀ (σ : Gal(K/k)) (x : M₁), f₃ (σ • x) = σ • f₃ x) →
    ∀ (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
      [Algebra V₁.functionField Ω₁] [IsSepClosure V₁.functionField Ω₁]
      [Algebra V₂.functionField Ω₂] [IsSepClosure V₂.functionField Ω₂],
    let x₁ := V₁.genericExtensionMorphism Ω₁
    let x₂ := V₂.genericExtensionMorphism Ω₂
    ∃ E : TopologicalAbelianization (π₁ᵉᵗ(x₁)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(x₂)),
      ∀ (σ : Gal(K/k)) (x : TopologicalAbelianization (π₁ᵉᵗ(x₁))),
        E (geometricAbelianGaloisAction k K U₁ (j₁ ≫ c₁) x₁ σ x) =
          geometricAbelianGaloisAction k K U₂ (j₂ ≫ c₂) x₂ σ (E x) := by
  intro β V₁ V₂ hV₁ hV₂ G₁ G₂ hc₁ hc₂ M₁ M₂ f₂ f₃ hf₂ hf₃ hk₂ hk₃ h₂ h₃
    Ω₁ Ω₂ hΩ₁ hΩ₂ hClosed₁ hClosed₂ hΩ₁alg hΩ₁sep hΩ₂alg hΩ₂sep x₁ x₂
  obtain ⟨A₁, hA₁⟩ :=
    exists_singlePuncture_arithmetic_fullTate_equiv k K c₁ ε₁ D₁ hD₁ j₁ hBoundary₁ Ω₁
  obtain ⟨A₂, hA₂⟩ :=
    exists_singlePuncture_arithmetic_fullTate_equiv k K c₂ ε₂ D₂ hD₂ j₂ hBoundary₂ Ω₂
  let : CompactSpace (FullTateModule M₁) :=
    Function.Surjective.compactSpace A₁.continuous A₁.surjective
  let T := FullTateModule.coprimeIsogenyEquiv f₂ f₃ hf₂ hf₃ hk₂ hk₃
  refine ⟨A₁.trans (T.trans A₂.symm), fun σ x => ?_⟩
  apply A₂.injective
  change A₂ (A₂.symm (T (A₁ (geometricAbelianGaloisAction k K U₁ (j₁ ≫ c₁) x₁ σ x)))) =
    A₂ (geometricAbelianGaloisAction k K U₂ (j₂ ≫ c₂) x₂ σ (A₂.symm (T (A₁ x))))
  rw [A₂.apply_symm_apply, hA₁, hA₂, A₂.apply_symm_apply]
  exact FullTateModule.coprimeIsogenyEquiv_commutes f₂ f₃ hf₂ hf₃ hk₂ hk₃
    (RelativeGroupLaw.AlgPoints.map (L := G₁) (hc := hc₁) σ.toAlgHom)
    (RelativeGroupLaw.AlgPoints.map (L := G₂) (hc := hc₂) σ.toAlgHom)
    (h₂ σ) (h₃ σ) (A₁ x)

end AnabelianGeometry.WeightFiltration
