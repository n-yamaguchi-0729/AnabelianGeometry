/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerLocalDeckScaling
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerChartGluing
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerRelativeOverlap

/-! # Global deck scalings on the actual glued Kummer cover -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open Scheme.Cover Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

variable {X T : Scheme.{u}} {n : ℕ} (D : AffineKummerChartData X n)

/-- Restrict a root of unity in global sections to an open. -/
def scaleAt (ζ : rootsOfUnity n Γ(X, ⊤)) (U : X.Opens) :
    rootsOfUnity n Γ(X, U) :=
  restrictRootsOfUnity (rO (le_top : U ≤ ⊤)) n ζ

private theorem scaleAt_restrict (ζ : rootsOfUnity n Γ(X, ⊤)) {U V : X.Opens}
    (h : V ≤ U) :
    restrictRootsOfUnity (rO h) n (scaleAt ζ U) = scaleAt ζ V := by
  apply Subtype.ext
  apply Units.ext
  change rO h (rO (le_top : U ≤ ⊤) ((ζ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) =
    rO (le_top : V ≤ ⊤) ((ζ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))
  exact rO_rO le_top h _

/-- The native root scaling on one affine chart over the original scheme. -/
def chartScale (ζ : rootsOfUnity n Γ(X, ⊤)) (i : X) : D.chart i ⟶ D.chart i := by
  let a : Γ(X, D.chartOpen i) := D.radicand i
  let π := kummerAffineRootProjection n a
  let g := (D.chart_isAffine i).fromSpec
  let s := kummerAffineScaleMap n a (scaleAt ζ (D.chartOpen i))
  have h : s ≫ (π ≫ g) = π ≫ g := kummerAffineScaleMap_projection_assoc n a _ g
  exact Over.homMk s h

variable [X.IsSeparated]

/-- The same native scaling on the ordered overlap. -/
def pairScale (ζ : rootsOfUnity n Γ(X, ⊤)) (i j : X) : D.pair (i, j) ⟶ D.pair (i, j) := by
  let a : Γ(X, D.overlapOpen i j) := D.overlapRadicand i j
  let π := kummerAffineRootProjection n a
  let g := (D.overlap_isAffine i j).fromSpec
  let s := kummerAffineScaleMap n a (scaleAt ζ (D.overlapOpen i j))
  have h : s ≫ (π ≫ g) = π ≫ g := kummerAffineScaleMap_projection_assoc n a _ g
  exact Over.homMk s h

theorem pairScale_inclusion (ζ : rootsOfUnity n Γ(X, ⊤)) (i j : X) :
    D.pairScale ζ i j ≫ D.inclusion i j = D.inclusion i j ≫ D.chartScale ζ i := by
  apply Over.OverMorphism.ext
  let f := D.leftCoefficients i j
  let a : Γ(X, D.chartOpen i) := D.radicand i
  have hζ : restrictRootsOfUnity f n (scaleAt ζ (D.chartOpen i)) = scaleAt ζ (D.overlapOpen i j) :=
    scaleAt_restrict ζ (inf_le_left : D.overlapOpen i j ≤ D.chartOpen i)
  change kummerAffineScaleMap n (f a) (scaleAt ζ (D.overlapOpen i j)) ≫
      kummerAffineRootRestriction n f a =
    kummerAffineRootRestriction n f a ≫ kummerAffineScaleMap n a (scaleAt ζ (D.chartOpen i))
  rw [← hζ]
  exact kummerAffineScaleMap_restriction n f a _

theorem pairScale_transition (ζ : rootsOfUnity n Γ(X, ⊤)) (i j : X) :
    D.pairScale ζ i j ≫ D.transition i j = D.transition i j ≫ D.pairScale ζ j i := by
  apply Over.OverMorphism.ext
  let f := D.swapCoefficients i j
  let a := D.overlapRadicand j i
  let η := scaleAt ζ (D.overlapOpen i j)
  let η' := scaleAt ζ (D.overlapOpen j i)
  let g := (D.swapFrame i j).hom
  let p := kummerAffineRootRestriction n f a
  have hζ : restrictRootsOfUnity f n η' = η :=
    scaleAt_restrict ζ (le_of_eq (inf_comm (D.chartOpen i) (D.chartOpen j)))
  have hScale : kummerAffineScaleMap n (f a) η ≫ p = p ≫ kummerAffineScaleMap n a η' := by
    rw [← hζ]
    exact kummerAffineScaleMap_restriction n f a η'
  have hFrame : kummerAffineScaleMap n (D.overlapRadicand i j) η ≫ g =
      g ≫ kummerAffineScaleMap n (f a) η :=
    kummerAffineScaleMap_frameChange n _ _ _ (D.swapped_radical i j) η
  change kummerAffineScaleMap n (D.overlapRadicand i j) η ≫ (g ≫ p) =
    (g ≫ p) ≫ kummerAffineScaleMap n a η'
  rw [← Category.assoc, hFrame, Category.assoc, hScale, Category.assoc]

omit [X.IsSeparated] in
theorem chartScale_one (i : X) : D.chartScale 1 i = 𝟙 (D.chart i) := by
  apply Over.OverMorphism.ext
  let a : Γ(X, D.chartOpen i) := D.radicand i
  let h : rootsOfUnity n Γ(X, ⊤) := 1
  change kummerAffineScaleMap n a (scaleAt h (D.chartOpen i)) = 𝟙 _
  have hs : scaleAt h (D.chartOpen i) = 1 := map_one _
  rw [hs, kummerAffineScaleMap_one]

omit [X.IsSeparated] in
theorem chartScale_mul (ζ η : rootsOfUnity n Γ(X, ⊤)) (i : X) :
    D.chartScale ζ i ≫ D.chartScale η i = D.chartScale (ζ * η) i := by
  apply Over.OverMorphism.ext
  let a : Γ(X, D.chartOpen i) := D.radicand i
  change kummerAffineScaleMap n a (scaleAt ζ (D.chartOpen i)) ≫
      kummerAffineScaleMap n a (scaleAt η (D.chartOpen i)) =
    kummerAffineScaleMap n a (scaleAt (ζ * η) (D.chartOpen i))
  rw [kummerAffineScaleMap_mul, show scaleAt (ζ * η) (D.chartOpen i) =
    scaleAt ζ (D.chartOpen i) * scaleAt η (D.chartOpen i) from map_mul _ _ _]

private theorem gluedEndomorphismOverlap
    {V₁ V₂ U₁ U₂ Y : Scheme.{u}}
    (f₁ : V₁ ⟶ U₁) (f₂ : V₂ ⟶ U₂) (t : V₁ ⟶ V₂)
    (i₁ : U₁ ⟶ Y) (i₂ : U₂ ⟶ Y)
    (v₁ : V₁ ⟶ V₁) (v₂ : V₂ ⟶ V₂) (s₁ : U₁ ⟶ U₁) (s₂ : U₂ ⟶ U₂)
    (h₁ : v₁ ≫ f₁ = f₁ ≫ s₁) (h₂ : v₂ ≫ f₂ = f₂ ≫ s₂)
    (ht : v₁ ≫ t = t ≫ v₂) (hi : t ≫ f₂ ≫ i₂ = f₁ ≫ i₁) :
    f₁ ≫ s₁ ≫ i₁ = (t ≫ f₂) ≫ s₂ ≫ i₂ := by
  calc
    f₁ ≫ s₁ ≫ i₁ = v₁ ≫ f₁ ≫ i₁ := ((reassoc_of% h₁) i₁).symm
    _ = v₁ ≫ t ≫ f₂ ≫ i₂ := congrArg (fun m ↦ v₁ ≫ m) hi.symm
    _ = t ≫ v₂ ≫ f₂ ≫ i₂ := (reassoc_of% ht) (f₂ ≫ i₂)
    _ = t ≫ f₂ ≫ s₂ ≫ i₂ := congrArg (fun m ↦ t ≫ m) ((reassoc_of% h₂) i₂)
    _ = (t ≫ f₂) ≫ s₂ ≫ i₂ := (Category.assoc t f₂ (s₂ ≫ i₂)).symm

theorem gluedScale_compat (ψ : T ⟶ X) (ζ : rootsOfUnity n Γ(X, ⊤)) :
    let G := D.gluingData ψ
    let F := relativeRecoveryFunctor ψ
    ∀ a : G.J × G.J,
      G.diagram.fst a ≫ (F.map (D.chartScale ζ a.1) ≫ G.ι a.1) =
        G.diagram.snd a ≫ (F.map (D.chartScale ζ a.2) ≫ G.ι a.2) := by
  intro G F a
  change X × X at a
  rcases a with ⟨i, j⟩
  have hi (i j : X) : F.map (D.pairScale ζ i j) ≫ G.f i j =
      G.f i j ≫ F.map (D.chartScale ζ i) := by
    change F.map (D.pairScale ζ i j) ≫ F.map (D.inclusion i j) =
      F.map (D.inclusion i j) ≫ F.map (D.chartScale ζ i)
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (D.pairScale_inclusion ζ i j)).trans (F.map_comp _ _))
  have ht : F.map (D.pairScale ζ i j) ≫ G.t i j =
      G.t i j ≫ F.map (D.pairScale ζ j i) := by
    change F.map (D.pairScale ζ i j) ≫ F.map (D.transition i j) =
      F.map (D.transition i j) ≫ F.map (D.pairScale ζ j i)
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (D.pairScale_transition ζ i j)).trans (F.map_comp _ _))
  change G.f i j ≫ F.map (D.chartScale ζ i) ≫ G.ι i =
    (G.t i j ≫ G.f j i) ≫ F.map (D.chartScale ζ j) ≫ G.ι j
  exact gluedEndomorphismOverlap (G.f i j) (G.f j i) (G.t i j) (G.ι i) (G.ι j)
    (F.map (D.pairScale ζ i j)) (F.map (D.pairScale ζ j i))
    (F.map (D.chartScale ζ i)) (F.map (D.chartScale ζ j))
    (hi i j) (hi j i) ht (G.glue_condition i j)

/-- A section-ring root of unity acts by the native root scalings on the
glued scheme, including after base change before gluing. -/
def gluedScaleMap (ψ : T ⟶ X) (ζ : rootsOfUnity n Γ(X, ⊤)) :
    (D.gluingData ψ).glued ⟶ (D.gluingData ψ).glued :=
  Multicoequalizer.desc (D.gluingData ψ).diagram _
    (fun i ↦ (relativeRecoveryFunctor ψ).map (D.chartScale ζ i) ≫ (D.gluingData ψ).ι i)
    (gluedScale_compat D ψ ζ)

@[reassoc]
theorem gluedScaleMap_chart (ψ : T ⟶ X) (ζ : rootsOfUnity n Γ(X, ⊤))
    (i : D.cover.I₀) :
    (D.gluingData ψ).ι i ≫ D.gluedScaleMap ψ ζ =
      (relativeRecoveryFunctor ψ).map (D.chartScale ζ i) ≫ (D.gluingData ψ).ι i :=
  Multicoequalizer.π_desc (D.gluingData ψ).diagram (D.gluingData ψ).glued
    (fun k ↦ (relativeRecoveryFunctor ψ).map (D.chartScale ζ k) ≫ (D.gluingData ψ).ι k)
    (gluedScale_compat D ψ ζ) i

theorem gluedScaleMap_over (ψ : T ⟶ X) (ζ : rootsOfUnity n Γ(X, ⊤))
    (q : (D.gluingData ψ).glued ⟶ T)
    (hq : ∀ i : D.cover.I₀, (D.gluingData ψ).ι i ≫ q =
      ((Over.pullback ψ).obj (D.chart i)).hom) :
    D.gluedScaleMap ψ ζ ≫ q = q := by
  apply (D.gluingData ψ).openCover.hom_ext
  change ∀ i : D.cover.I₀, (D.gluingData ψ).ι i ≫ (D.gluedScaleMap ψ ζ ≫ q) =
    (D.gluingData ψ).ι i ≫ q
  intro i
  let a := (Over.pullback ψ).map (D.chartScale ζ i)
  let k := (D.gluingData ψ).ι i
  let s := D.gluedScaleMap ψ ζ
  have hk : k ≫ s = a.left ≫ k := D.gluedScaleMap_chart ψ ζ i
  have hh := congrArg (fun f : ((Over.pullback ψ).obj (D.chart i)).left ⟶ T ↦ a.left ≫ f) (hq i)
  change k ≫ (s ≫ q) = k ≫ q
  exact (Category.assoc k s q).symm.trans
    ((congrArg (fun m : ((Over.pullback ψ).obj (D.chart i)).left ⟶ (D.gluingData ψ).glued ↦
      m ≫ q) hk).trans
      ((Category.assoc a.left k q).trans (hh.trans ((Over.w a).trans (hq i).symm))))

theorem gluedScaleMap_one (ψ : T ⟶ X) :
    D.gluedScaleMap ψ 1 = 𝟙 (D.gluingData ψ).glued := by
  apply (D.gluingData ψ).openCover.hom_ext
  change ∀ i : D.cover.I₀, (D.gluingData ψ).ι i ≫ D.gluedScaleMap ψ 1 =
    (D.gluingData ψ).ι i ≫ 𝟙 (D.gluingData ψ).glued
  intro i
  let G := D.gluingData ψ
  let F := relativeRecoveryFunctor ψ
  have hi : F.map (D.chartScale 1 i) = 𝟙 (G.U i) :=
    (congrArg F.map (D.chartScale_one i)).trans (F.map_id _)
  refine (D.gluedScaleMap_chart ψ 1 i).trans ?_
  exact (congrArg (· ≫ G.ι i) hi).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem gluedScaleMap_mul (ψ : T ⟶ X) (ζ η : rootsOfUnity n Γ(X, ⊤)) :
    D.gluedScaleMap ψ ζ ≫ D.gluedScaleMap ψ η = D.gluedScaleMap ψ (ζ * η) := by
  apply (D.gluingData ψ).openCover.hom_ext
  change ∀ i : D.cover.I₀,
    (D.gluingData ψ).ι i ≫ (D.gluedScaleMap ψ ζ ≫ D.gluedScaleMap ψ η) =
      (D.gluingData ψ).ι i ≫ D.gluedScaleMap ψ (ζ * η)
  intro i
  let G := D.gluingData ψ
  let F := relativeRecoveryFunctor ψ
  let Sζ := D.gluedScaleMap ψ ζ
  let Sη := D.gluedScaleMap ψ η
  let sζ := D.chartScale ζ i
  let sη := D.chartScale η i
  have hi : F.map sζ ≫ F.map sη = F.map (D.chartScale (ζ * η) i) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (D.chartScale_mul ζ η i))
  let k := G.ι i
  let a := F.map sζ
  let b := F.map sη
  let c := F.map (D.chartScale (ζ * η) i)
  let S := D.gluedScaleMap ψ (ζ * η)
  have hζ : k ≫ Sζ = a ≫ k := D.gluedScaleMap_chart ψ ζ i
  have hη : k ≫ Sη = b ≫ k := D.gluedScaleMap_chart ψ η i
  have hζη : k ≫ S = c ≫ k := D.gluedScaleMap_chart ψ (ζ * η) i
  change k ≫ (Sζ ≫ Sη) = k ≫ S
  exact (Category.assoc k Sζ Sη).symm.trans
    ((congrArg (fun m : G.U i ⟶ G.glued ↦ m ≫ Sη) hζ).trans
      ((Category.assoc a k Sη).trans
        ((congrArg (fun m : G.U i ⟶ G.glued ↦ a ≫ m) hη).trans
          ((Category.assoc a b k).symm.trans
            ((congrArg (fun m : G.U i ⟶ G.U i ↦ m ≫ k) hi).trans hζη.symm)))))

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
