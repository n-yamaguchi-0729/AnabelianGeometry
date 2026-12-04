/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerGluingAffineScaling
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerChartScalarSpecialization

/-! # One relative finite étale cover and its actual deck morphisms -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

variable {T : Scheme.{u}}

/-- Cartesian root charts retaining the original action of the relative base scalars. -/
def HasNativeDeckCharts {R : Type u} [CommRing R] (c : T ⟶ Spec (.of R))
    {n : ℕ} (D : AffineKummerChartData T n) (W : FiniteEtale T)
    (sc : rootsOfUnity n R → (W ⟶ W)) : Prop :=
  ∀ (i : T) (B : CommRingCat.{u}) (f : Γ(T, D.chartOpen i) →+* B),
        let a := f (D.radicand i)
        let r := Spec.map (CommRingCat.ofHom f) ≫ D.cover.f i
        let e := (Spec.preimage (r ≫ c)).hom
        ∃ b : Spec (.of (AdjoinRoot (Polynomial.X ^ n - Polynomial.C a))) ⟶ W.left,
          IsPullback (kummerAffineRootProjection n a) b r W.hom ∧
          ∀ ζ, kummerAffineScaleMap n a (restrictRootsOfUnity e n ζ) ≫ b = b ≫ (sc ζ).left

variable [T.IsSeparated]

/-- The same glued cover works over every test point, with the deck labels from
its original affine base. Each coefficient extension gives a native Cartesian chart. -/
theorem exists_commonDeckCover_with_cartesianRootCharts
    {R : Type u} [CommRing R] (c : T ⟶ Spec (.of R))
    {n : ℕ} (D : AffineKummerChartData T n) (hn : 0 < n) (hnR : IsUnit (n : R)) :
    ∃ W : FiniteEtale T, ∃ sc : rootsOfUnity n R → (W ⟶ W),
      sc 1 = 𝟙 W ∧ (∀ ζ η, sc (ζ * η) = sc η ≫ sc ζ) ∧
      D.HasNativeDeckCharts c W sc := by
  let s := restrictRootsOfUnity (scalarToGlobalSections c) n
  have hnT : IsUnit (n : Γ(T, ⊤)) := by
    simpa only [map_natCast] using hnR.map (scalarToGlobalSections c)
  obtain ⟨q, hq, hchart, hRoot⟩ := D.exists_finiteEtale_glued_with_scaledAffineFibers (𝟙 T) hn hnT
  let W := FiniteEtale.mk q
  let sc (ζ : rootsOfUnity n R) : W ⟶ W :=
    MorphismProperty.Over.homMk (D.gluedScaleMap (𝟙 T) (s ζ))
      (D.gluedScaleMap_over (𝟙 T) (s ζ) q hchart)
  refine ⟨W, sc, ?_, ?_, ?_⟩
  · apply MorphismProperty.Comma.Hom.ext'
    apply Over.OverMorphism.ext
    change D.gluedScaleMap (𝟙 T) (s 1) = 𝟙 _
    rw [map_one, D.gluedScaleMap_one]
  · intro ζ η
    apply MorphismProperty.Comma.Hom.ext'
    apply Over.OverMorphism.ext
    change D.gluedScaleMap (𝟙 T) (s (ζ * η)) =
      D.gluedScaleMap (𝟙 T) (s η) ≫ D.gluedScaleMap (𝟙 T) (s ζ)
    rw [map_mul, mul_comm (s ζ) (s η), D.gluedScaleMap_mul]
  · intro i B f a r e
    obtain ⟨b, hb, hs⟩ := hRoot i B r f (Category.comp_id r)
    refine ⟨b, hb, fun ζ ↦ ?_⟩
    have hSpec : Spec.map (CommRingCat.ofHom f) ≫ (D.chart_isAffine i).fromSpec ≫ c =
        Spec.map (CommRingCat.ofHom e) :=
      (Spec.map_preimage (r ≫ c)).symm
    have hScale := restrictRootsOfUnity_scalar_chart_eq_of_point c (D.chart_isAffine i) f e hSpec
      n ζ
    change restrictRootsOfUnity f n (scaleAt (s ζ) (D.chartOpen i)) =
      restrictRootsOfUnity e n ζ at hScale
    rw [← hScale]
    exact hs (s ζ)

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
