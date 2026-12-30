/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOriginalAlignedGeometricComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalProjectionCompletedActions

/-! # Geometric groups on the projection of the original completed marked curve -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

/-- The projection through the specified split model supplies the actual
geometric mixed and abelian comparisons and their Frobenius and inertia
squares for the original curve. -/
theorem exists_originalCompletedMarkedProjectionComparison
    (sigma : Set ℕ) {k K F E L : Type}
    [Field k] [Field K] [Field F] [Field E] [Field L]
    [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    [Algebra F E] [Algebra E L] [Algebra K L] [IsSepClosure k K] [IsSepClosure E L]
    (hField : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    {C X XF XE : Scheme} [IsIntegral X] [IsIntegral XE]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace XE] [QuasiSeparatedSpace XE]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
    (fF : XF ⟶ Spec (.of F)) (fE : XE ⟶ Spec (.of E)) (q : XF ⟶ X)
    (hCart : IsPullback fF q (Spec.algebraMap k F) (j ≫ c)) :
    let f := j ≫ c
    let bE := Spec.algebraMap E L
    let bK := Spec.algebraMap k K
    let bF := Spec.algebraMap F K
    let W := pullback bE fE
    let w := pullback.fst bE fE
    let V := pullback bK f
    let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    let _ : IsIntegral V := originalGeometricOpen_isIntegral k K c j
    let _ : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (pullback.snd bK f)
    ∀ [IsIntegral W] (mE : TameGenericMarking E L fE) (mK : TameGenericMarking k K f)
      (P : W ⟶ pullback bF fF)
      (_hP : IsPullback w P (Spec.algebraMap K L) (pullback.fst bF fF))
      (G : W ≅ W) (σ : Gal(K/F))
      (_hFrob : G.hom ≫ P = P ≫ (coefficientBaseChangeIso F K fF σ).hom)
      (_hInertia : ∀ (τ : Gal(L/E)) (γ : Gal(K/F)),
        (∀ z, τ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L fE τ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso F K fF γ).hom),
    ∃ (P₀ : W ⟶ V) (hP₀ : IsPullback w P₀ (Spec.algebraMap K L) (pullback.fst bK f)),
      P₀ ≫ pullback.snd bK f = P ≫ pullback.snd bF fF ≫ q ∧
      G.hom ≫ P₀ = P₀ ≫ (coefficientBaseChangeIso k K f (σ.restrictScalars k)).hom ∧
      ∃ hInertia₀ : ∀ (τ : Gal(L/E)) (γ : Gal(K/k)),
        (∀ z, τ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L fE τ).hom ≫ P₀ =
          P₀ ≫ (coefficientBaseChangeIso k K f γ).hom,
      type_of% (exists_descendedOriginalAlignedGeometricComparison sigma k E K L
        c j fE P₀ hP₀ hInertia₀ mE mK) := by
  intro f bE bK bF W w V hIntC hIntV hCompV hIntW mE mK P hP G σ hFrob hInertia
  obtain ⟨P₀, hP₀, hSnd, hFrob₀, hInertia₀⟩ :=
    exists_originalProjection_with_completedActions
      hField f fF fE q hCart P hP G σ hFrob hInertia
  exact ⟨P₀, hP₀, hSnd, hFrob₀, hInertia₀,
    exists_descendedOriginalAlignedGeometricComparison sigma k E K L
      c j fE P₀ hP₀ hInertia₀ mE mK⟩

end AnabelianGeometry.WeightFiltration
