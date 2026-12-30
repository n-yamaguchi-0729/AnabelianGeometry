/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerGluedDeckScaling
public import Nyll.SchemeTheory.FiniteEtale.RelativePullbackGluing
public import Nyll.SchemeTheory.Gluing.RelativePullback

/-! # Deck scalings on actual affine fibres of glued Kummer covers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits
open AlgebraicGeometry.Scheme.Cover

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

open AlgebraicGeometry Scheme.Modules.GlueOfCocycle

variable {X T : Scheme.{u}} [X.IsSeparated] {n : ℕ} (D : AffineKummerChartData X n)

/-- Every affine point that factors through a specified frame chart sees
its actual root algebra after extension of the coefficient ring, with the original deck scalings. -/
theorem exists_finiteEtale_glued_with_scaledAffineFibers
    (ψ : T ⟶ X) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    let G := D.gluingData ψ
    ∃ q : G.glued ⟶ T, IsFiniteEtale q ∧
      (∀ i : X, G.ι i ≫ q = ((Over.pullback ψ).obj (D.chart i)).hom) ∧
      ∀ (i : X) (B : CommRingCat.{u}) (ρ : Spec B ⟶ T)
        (f : Γ(X, D.chartOpen i) →+* B),
        ρ ≫ ψ = Spec.map (CommRingCat.ofHom f) ≫ D.cover.f i →
        let p := kummerAffineRootProjection n (f (D.radicand i))
        ∃ w : Spec (.of (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (f (D.radicand i))))) ⟶
            G.glued,
          IsPullback p w ρ q ∧
          ∀ ζ : rootsOfUnity n Γ(X, ⊤),
            kummerAffineScaleMap n (f (D.radicand i))
              (restrictRootsOfUnity f n (scaleAt ζ (D.chartOpen i))) ≫ w =
                w ≫ D.gluedScaleMap ψ ζ := by
  intro G
  have hFinite : ∀ i : D.cover.I₀, IsFiniteEtale (D.projection i) := fun i ↦ by
    have h := hnUnit.map (rO (le_top : D.chartOpen i ≤ ⊤))
    have hi : IsUnit (n : Γ(X, D.chartOpen i)) := by simpa only [map_natCast] using h
    exact D.isFiniteEtale_projection i hn hi
  obtain ⟨q, hq, hchart⟩ :=
    @AlgebraicGeometry.FiniteEtale.exists_relativePullbackGlue_finiteEtale_cartesian
      X T D.cover D.chart D.pair D.inclusion D.projection (fun _ ↦ rfl) D.otherProjection
      D.isPullback_pair D.transition D.transition_structure ψ
      (D.pullback_transition_diagonal ψ) (D.pullback_nativeTripleTransition_cycle ψ) hFinite
  refine ⟨q, hq, fun i ↦ (hchart i).1, ?_⟩
  intro i B ρ f hρ p
  let i₀ : D.cover.I₀ := i
  let Z := Scheme.Cover.gluingChartOver D.cover i₀
  let A₀ := D.chart i
  let Y : A₀ ⟶ Z := Over.homMk (D.projection i) rfl
  let U₀ := (Over.pullback ψ).obj Z
  let V₀ := (Over.pullback ψ).obj A₀
  let y : V₀ ⟶ U₀ := (Over.pullback ψ).map Y
  let fₛ : Spec B ⟶ Z.left := Spec.map (CommRingCat.ofHom f)
  let Q := Spec (.of (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (f (D.radicand i)))))
  let e : Q ⟶ A₀.left := kummerAffineRootRestriction n f (D.radicand i)
  have hρ₀ : ρ ≫ ψ = fₛ ≫ Z.hom := hρ
  let u : Spec B ⟶ U₀.left := pullback.lift fₛ ρ hρ₀.symm
  have hcoef : IsPullback p e fₛ Y.left :=
    isPullback_kummerAffineRootRestriction n f (D.radicand i : Γ(X, D.chartOpen i))
  have hw : e ≫ A₀.hom = (p ≫ ρ) ≫ ψ := by
    rw [← Over.w Y, ← Category.assoc, ← hcoef.w]
    simp only [Category.assoc, hρ₀]
  let w : Q ⟶ V₀.left :=
    pullback.lift e (p ≫ ρ) hw
  have huf : u ≫ pullback.fst Z.hom ψ = fₛ := pullback.lift_fst _ _ _
  have hus : u ≫ U₀.hom = ρ := pullback.lift_snd _ _ _
  have hwf : w ≫ pullback.fst A₀.hom ψ = e := pullback.lift_fst _ _ _
  have hws : w ≫ V₀.hom = p ≫ ρ := pullback.lift_snd _ _ _
  have hbase : IsPullback y.left (pullback.fst A₀.hom ψ) (pullback.fst Z.hom ψ) Y.left :=
    Scheme.Cover.overCoefficientPullback_isPullback ψ Y
  have hcomm : w ≫ y.left = p ≫ u := by
    apply pullback.hom_ext
    · calc
        (w ≫ y.left) ≫ pullback.fst Z.hom ψ =
            (w ≫ pullback.fst A₀.hom ψ) ≫ Y.left := by
          simp only [Category.assoc, hbase.w]
        _ = e ≫ Y.left := by rw [hwf]
        _ = p ≫ fₛ := hcoef.w.symm
        _ = (p ≫ u) ≫ pullback.fst Z.hom ψ := by rw [Category.assoc, huf]
    · change (w ≫ y.left) ≫ U₀.hom = (p ≫ u) ≫ U₀.hom
      rw [Category.assoc, Over.w y, hws, Category.assoc, hus]
  have hsquare : IsPullback (w ≫ pullback.fst A₀.hom ψ) p
      Y.left (u ≫ pullback.fst Z.hom ψ) := by
    rw [hwf, huf]
    exact hcoef.flip
  have hsmall := (IsPullback.of_right hsquare hcomm hbase.flip).flip
  have hglued : IsPullback y.left (G.ι i₀) U₀.hom q := (hchart i₀).2
  refine ⟨w ≫ G.ι i₀, ?_, ?_⟩
  · simpa only [hus] using hsmall.paste_vert hglued
  · intro ζ
    let a : Γ(X, D.chartOpen i) := D.radicand i
    let η := scaleAt ζ (D.chartOpen i)
    let s := kummerAffineScaleMap n (f a) (restrictRootsOfUnity f n η)
    let g := D.chartScale ζ i
    let g' := (Over.pullback ψ).map g
    have hcoefScale : s ≫ e = e ≫ g.left := kummerAffineScaleMap_restriction n f a η
    have hprojScale : s ≫ p = p := kummerAffineScaleMap_projection n (f a) _
    have hbaseScale : g'.left ≫ pullback.fst A₀.hom ψ = pullback.fst A₀.hom ψ ≫ g.left :=
      (Scheme.Cover.overCoefficientPullback_isPullback ψ g).w
    have hwScale : s ≫ w = w ≫ g'.left := by
      apply pullback.hom_ext
      · calc
          (s ≫ w) ≫ pullback.fst A₀.hom ψ = s ≫ e := by rw [Category.assoc, hwf]
          _ = e ≫ g.left := hcoefScale
          _ = (w ≫ g'.left) ≫ pullback.fst A₀.hom ψ := by
            rw [Category.assoc, hbaseScale, ← Category.assoc, hwf]
      · change (s ≫ w) ≫ V₀.hom = (w ≫ g'.left) ≫ V₀.hom
        calc
          _ = s ≫ (p ≫ ρ) := by rw [Category.assoc, hws]
          _ = (s ≫ p) ≫ ρ := (Category.assoc _ _ _).symm
          _ = p ≫ ρ := congrArg (· ≫ ρ) hprojScale
          _ = (w ≫ g'.left) ≫ V₀.hom := by rw [Category.assoc, Over.w g', hws]
    change s ≫ (w ≫ G.ι i₀) = (w ≫ G.ι i₀) ≫ D.gluedScaleMap ψ ζ
    calc
      _ = (s ≫ w) ≫ G.ι i₀ := (Category.assoc _ _ _).symm
      _ = (w ≫ g'.left) ≫ G.ι i₀ := congrArg (· ≫ G.ι i₀) hwScale
      _ = w ≫ (g'.left ≫ G.ι i₀) := Category.assoc _ _ _
      _ = w ≫ (G.ι i₀ ≫ D.gluedScaleMap ψ ζ) :=
        congrArg (w ≫ ·) (D.gluedScaleMap_chart ψ ζ i₀).symm
      _ = _ := (Category.assoc _ _ _).symm

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
