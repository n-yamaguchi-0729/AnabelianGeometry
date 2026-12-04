/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteEtaleGeometricAbelianCover
public import Nyll.JacobianVarieties.Albanese.GenusOneFundamentalGroupCommutative
public import Nyll.ProCGroups.Abelian.CoprimeIndexAbelianEquivalence

/-! # Geometric abelianization under proper finite étale covers of coprime degree -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- Two finite étale maps of degrees two and three into the same proper
genus-one curve give a Galois-equivariant isomorphism of the actual
geometric abelianizations. -/
theorem exists_geometricAbelianEquiv_of_proper_finiteEtale_two_and_three
    (k K : Type) [Field k] [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] [IsSepClosure k K]
    {C₁ C₂ : Scheme}
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂]
    (a₂ a₃ : C₁ ⟶ C₂) [IsFiniteEtale a₂] [IsFiniteEtale a₃]
    (ha₂ : a₂ ≫ c₂ = c₁) (ha₃ : a₃ ≫ c₂ = c₁)
    (hdeg₂ : ∀ b, a₂.finrank b = 2) (hdeg₃ : ∀ b, a₃.finrank b = 3) :
    let β := Spec.algebraMap k K
    let X := pullback β c₁
    let Y := pullback β c₂
    let : IsIntegral X := GeometricallyIntegral.geometrically_isIntegral (f := c₁) β
      (pullback.snd β c₁) (pullback.fst β c₁) (IsPullback.of_hasPullback β c₁).flip
    let : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral (f := c₂) β
      (pullback.snd β c₂) (pullback.fst β c₂) (IsPullback.of_hasPullback β c₂).flip
    let : CompactSpace C₁ := QuasiCompact.compactSpace_of_compactSpace c₁
    let : CompactSpace C₂ := QuasiCompact.compactSpace_of_compactSpace c₂
    let : QuasiSeparatedSpace C₁ := quasiSeparatedSpace_of_quasiSeparated c₁
    let : QuasiSeparatedSpace C₂ := quasiSeparatedSpace_of_quasiSeparated c₂
    let _ : Algebra K Y.functionField := (baseToFunctionField (pullback.fst β c₂)).toAlgebra
    genusFF K Y.functionField = 1 →
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω]
      (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y),
      x ≫ pullback.fst β c₁ = y ≫ pullback.fst β c₂ →
    ∃ E : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(y)),
      ∀ (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        E (geometricAbelianGaloisAction k K C₁ c₁ x σ z) =
          geometricAbelianGaloisAction k K C₂ c₂ y σ (E z) := by
  intro β X Y hX hY hC₁ hC₂ hCSep₁ hCSep₂ hAlg hg Ω hΩ hClosed x y hxy
  let cK := pullback.fst β c₂
  let : IsProper cK := inferInstanceAs (IsProper (pullback.fst β c₂))
  let : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  let : SmoothOfRelativeDimension 1 cK := MorphismProperty.of_isPullback
    (P := @SmoothOfRelativeDimension 1) (IsPullback.of_hasPullback β c₂).flip
    ‹SmoothOfRelativeDimension 1 c₂›
  have hComm := JacobianVarieties.Albanese.fundamentalGroup_mul_comm_of_genusFF_eq_one cK hg y
  obtain ⟨F₂, hI₂, hD₂, hF₂⟩ := exists_equivariant_geometricAbelianMap_of_finiteEtale
    k K c₁ c₂ a₂ ha₂ 2 hdeg₂ x y hxy hComm
  obtain ⟨F₃, hI₃, hD₃, hF₃⟩ := exists_equivariant_geometricAbelianMap_of_finiteEtale
    k K c₁ c₂ a₃ ha₃ 3 hdeg₃ x y hxy hComm
  let : TotallyDisconnectedSpace (TopologicalAbelianization (π₁ᵉᵗ(x))) :=
    totallyDisconnectedSpace_quotient_closedNormal _ (Subgroup.isClosed_closedCommutator _)
  let : TotallyDisconnectedSpace (TopologicalAbelianization (π₁ᵉᵗ(y))) :=
    totallyDisconnectedSpace_quotient_closedNormal _ (Subgroup.isClosed_closedCommutator _)
  obtain ⟨E, hE⟩ := ProC.exists_equivariantEquiv_of_index_two_and_three F₂ F₃ hI₂ hI₃ hD₂ hD₃
  exact ⟨E, fun σ z => hE (geometricAbelianGaloisContinuousAut k K C₁ c₁ x σ)
    (geometricAbelianGaloisContinuousAut k K C₂ c₂ y σ) (hF₂ σ) (hF₃ σ) z⟩

end AnabelianGeometry.WeightFiltration
