/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CoprimeProperEtaleAbelianComparison
public import Nyll.AnabelianGeometry.WeightFiltration.SinglePunctureAbelianComparison

/-! # Comparing punctured genus-one curves through proper finite étale maps -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- Finite étale maps of degrees two and three between the proper models
give a Galois-equivariant isomorphism on the geometric abelianizations
of the original once-punctured curves. -/
theorem exists_singlePuncture_geometricAbelianEquiv_of_proper_finiteEtale_two_and_three
    (k K : Type) [Field k] [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [IsSepClosure k K]
    {C₁ C₂ U₁ U₂ : Scheme}
    [IsIntegral U₁] [CompactSpace U₁] [QuasiSeparatedSpace U₁]
    [IsIntegral U₂] [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂]
    (a₂ a₃ : C₁ ⟶ C₂) [IsFiniteEtale a₂] [IsFiniteEtale a₃]
    (ha₂ : a₂ ≫ c₂ = c₁) (ha₃ : a₃ ≫ c₂ = c₁)
    (hdeg₂ : ∀ b, a₂.finrank b = 2) (hdeg₃ : ∀ b, a₃.finrank b = 3)
    (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
    (j₁ : U₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂]
    (hBoundary₁ : (Set.range j₁)ᶜ = ({ε₁.val (IsLocalRing.closedPoint k)} : Set C₁))
    (hBoundary₂ : (Set.range j₂)ᶜ = ({ε₂.val (IsLocalRing.closedPoint k)} : Set C₂)) :
    let β := Spec.algebraMap k K
    let Y := pullback β c₂
    let : IsIntegral Y := originalGeometricProper_isIntegral k K c₂
    let _ : Algebra K Y.functionField := (baseToFunctionField (pullback.fst β c₂)).toAlgebra
    let V₁ := pullback β (j₁ ≫ c₁)
    let V₂ := pullback β (j₂ ≫ c₂)
    let : IsIntegral V₁ := originalGeometricOpen_isIntegral k K c₁ j₁
    let : IsIntegral V₂ := originalGeometricOpen_isIntegral k K c₂ j₂
    genusFF K Y.functionField = 1 →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω]
      (x₁ : Spec (.of Ω) ⟶ V₁) (x₂ : Spec (.of Ω) ⟶ V₂),
      x₁ ≫ pullback.fst β (j₁ ≫ c₁) = x₂ ≫ pullback.fst β (j₂ ≫ c₂) →
    ∃ E : TopologicalAbelianization (π₁ᵉᵗ(x₁)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(x₂)),
      ∀ (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x₁))),
        E (geometricAbelianGaloisAction k K U₁ (j₁ ≫ c₁) x₁ σ z) =
          geometricAbelianGaloisAction k K U₂ (j₂ ≫ c₂) x₂ σ (E z) := by
  intro β Y hY hAlg V₁ V₂ hV₁ hV₂ hg Ω hΩ hClosed x₁ x₂ hxy
  obtain ⟨E₁, _, hE₁⟩ := exists_singlePuncture_geometricAbelianEquiv k K c₁ ε₁ j₁ hBoundary₁ x₁
  obtain ⟨E₂, _, hE₂⟩ := exists_singlePuncture_geometricAbelianEquiv k K c₂ ε₂ j₂ hBoundary₂ x₂
  let J₁ := coefficientModelMap β c₁ j₁
  let J₂ := coefficientModelMap β c₂ j₂
  have hJ₁ : J₁ ≫ pullback.fst β c₁ = pullback.fst β (j₁ ≫ c₁) := pullback.lift_fst _ _ _
  have hJ₂ : J₂ ≫ pullback.fst β c₂ = pullback.fst β (j₂ ≫ c₂) := pullback.lift_fst _ _ _
  have h₁ : (x₁ ≫ J₁) ≫ pullback.fst β c₁ = x₁ ≫ pullback.fst β (j₁ ≫ c₁) :=
    (Category.assoc _ _ _).trans (congrArg (fun a => x₁ ≫ a) hJ₁)
  have h₂ : (x₂ ≫ J₂) ≫ pullback.fst β c₂ = x₂ ≫ pullback.fst β (j₂ ≫ c₂) :=
    (Category.assoc _ _ _).trans (congrArg (fun a => x₂ ≫ a) hJ₂)
  obtain ⟨T, hT⟩ := exists_geometricAbelianEquiv_of_proper_finiteEtale_two_and_three
    k K c₁ c₂ a₂ a₃ ha₂ ha₃ hdeg₂ hdeg₃ hg (x₁ ≫ J₁) (x₂ ≫ J₂) (h₁.trans (hxy.trans h₂.symm))
  refine ⟨E₁.trans (T.trans E₂.symm), fun σ z => E₂.injective ?_⟩
  change E₂ (E₂.symm (T (E₁ (geometricAbelianGaloisAction k K U₁ (j₁ ≫ c₁) x₁ σ z)))) =
    E₂ (geometricAbelianGaloisAction k K U₂ (j₂ ≫ c₂) x₂ σ (E₂.symm (T (E₁ z))))
  rw [E₂.apply_symm_apply, hE₁, hT, hE₂, E₂.apply_symm_apply]

end AnabelianGeometry.WeightFiltration
