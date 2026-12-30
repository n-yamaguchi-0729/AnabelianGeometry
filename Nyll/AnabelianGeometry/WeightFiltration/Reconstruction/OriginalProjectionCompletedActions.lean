/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalGeometricFibreAcrossSplitField
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedGenericSquareFields

/-! # Original geometric projections with the chosen Frobenius and inertia -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The projection from the completed geometric fibre to the original one
carries the actual Frobenius and inertia labels supplied by the common
coefficient square. It keeps the original projection to the open curve. -/
theorem exists_originalProjection_with_completedActions
    {k K F E L : Type} [Field k] [Field K] [Field F] [Field E] [Field L]
    [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    [Algebra F E] [Algebra E L] [Algebra K L]
    (hField : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    {X XF XE : Scheme} (f : X ⟶ Spec (.of k)) (fF : XF ⟶ Spec (.of F))
    (fE : XE ⟶ Spec (.of E)) (q : XF ⟶ X)
    (hCart : IsPullback fF q (Spec.algebraMap k F) f) :
    let bE := Spec.algebraMap E L
    let bK := Spec.algebraMap k K
    let bF := Spec.algebraMap F K
    let W := pullback bE fE
    let w := pullback.fst bE fE
    ∀ (P : W ⟶ pullback bF fF)
      (_hP : IsPullback w P (Spec.algebraMap K L) (pullback.fst bF fF))
      (G : W ≅ W) (σ : Gal(K/F))
      (_hFrob : G.hom ≫ P = P ≫ (coefficientBaseChangeIso F K fF σ).hom)
      (_hInertia : ∀ (τ : Gal(L/E)) (γ : Gal(K/F)),
        (∀ z, τ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L fE τ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso F K fF γ).hom),
    ∃ P₀ : W ⟶ pullback bK f,
      IsPullback w P₀ (Spec.algebraMap K L) (pullback.fst bK f) ∧
      P₀ ≫ pullback.snd bK f = P ≫ pullback.snd bF fF ≫ q ∧
      G.hom ≫ P₀ = P₀ ≫ (coefficientBaseChangeIso k K f (σ.restrictScalars k)).hom ∧
      ∀ (τ : Gal(L/E)) (γ : Gal(K/k)),
        (∀ z, τ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L fE τ).hom ≫ P₀ =
          P₀ ≫ (coefficientBaseChangeIso k K f γ).hom := by
  intro bE bK bF W w P hP G σ hFrob hInertia
  obtain ⟨P₀, hP₀, hProjection, hActions⟩ :=
    exists_originalGeometricProjection_of_splitProjection f fF q hCart w P hP
  refine ⟨P₀, hP₀, hProjection, hActions G.hom σ hFrob, ?_⟩
  intro τ γ hγ
  obtain ⟨γF, hRestrict, hLabel⟩ :=
    originalAut_fixes_splitField_of_completedCoefficient hField τ γ hγ
  rw [← hRestrict]
  exact hActions _ γF (hInertia τ γF hLabel)

end AnabelianGeometry.WeightFiltration
