/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineKummerFrames
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineOpenKummerOverlap

/-! # The relative pairwise overlap data of a Kummer cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite Polynomial
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The affine frames of a Kummer cover, recorded by the radicands and their
actual transition cocycle. -/
structure AffineKummerChartData (X : Scheme.{u}) (n : ℕ) where
  /-- An affine neighborhood for each point. -/
  opens : X → X.affineOpens
  /-- Each index belongs to its own neighborhood. -/
  mem : ∀ i : X, i ∈ (opens i).val
  /-- The unit radicand on each chart. -/
  radicand : ∀ i : X, Γ(X, (opens i).val)ˣ
  /-- The ratios of the local frames. -/
  cocycle : UnitCocycle (fun i ↦ (opens i).val)
  /-- The local equations transform by the prescribed frame ratios. -/
  radicand_restrict : ∀ i j : X,
    rO (inf_le_right : (opens i).val ⊓ (opens j).val ≤ (opens j).val) (radicand j : Γ(X,
      (opens j).val)) =
      (cocycle.u i j) ^ n *
        rO (inf_le_left : (opens i).val ⊓ (opens j).val ≤ (opens i).val) (radicand i : Γ(X,
          (opens i).val))

theorem nonempty_affineKummerChartData {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertible L) (n : ℕ) (α : L.tensorPow n ≅ 𝟙_ X.Modules) :
    Nonempty (AffineKummerChartData X n) := by
  obtain ⟨U, _, c, a, hmem, _, _, _, hrel⟩ := exists_affineKummerFrameData hL n α
  exact ⟨⟨U, hmem, a, c, hrel⟩⟩

namespace AffineKummerChartData

variable {X : Scheme.{u}} {n : ℕ} (D : AffineKummerChartData X n)

/-- The affine open chosen at this point. -/
abbrev chartOpen (i : X) : X.Opens := (D.opens i).val

theorem chart_isAffine (i : X) : IsAffineOpen (D.chartOpen i) := (D.opens i).property

/-- The intersection of the two affine opens. -/
abbrev overlapOpen (i j : X) : X.Opens := D.chartOpen i ⊓ D.chartOpen j

/-- Restriction from the first open to the intersection. -/
abbrev leftCoefficients (i j : X) : Γ(X, D.chartOpen i) →+* Γ(X, D.overlapOpen i j) :=
  rO (inf_le_left : D.overlapOpen i j ≤ D.chartOpen i)

/-- Restriction from the second open to the intersection. -/
abbrev rightCoefficients (i j : X) : Γ(X, D.chartOpen j) →+* Γ(X, D.overlapOpen i j) :=
  rO (inf_le_right : D.overlapOpen i j ≤ D.chartOpen j)

/-- Restriction identifying the rings of the two ordered intersections. -/
abbrev swapCoefficients (i j : X) : Γ(X, D.overlapOpen j i) →+* Γ(X, D.overlapOpen i j) :=
  rO (le_of_eq (inf_comm (D.chartOpen i) (D.chartOpen j)))

/-- The first radicand restricted to the intersection. -/
abbrev overlapRadicand (i j : X) : Γ(X, D.overlapOpen i j) :=
  D.leftCoefficients i j (D.radicand i)

/-- The actual unit specified by the cocycle on this intersection. -/
noncomputable def transitionUnit (i j : X) : Γ(X, D.overlapOpen i j)ˣ :=
  (D.cocycle.isUnit i j).unit

@[simp]
theorem transitionUnit_val (i j : X) :
    (D.transitionUnit i j : Γ(X, D.overlapOpen i j)) = D.cocycle.u i j :=
  (D.cocycle.isUnit i j).unit_spec

theorem swapped_radical (i j : X) :
    D.swapCoefficients i j (D.overlapRadicand j i) =
      (D.transitionUnit i j : Γ(X, D.overlapOpen i j)) ^ n * D.overlapRadicand i j := by
  rw [transitionUnit_val]
  exact (rO_rO _ _ (D.radicand j : Γ(X, D.chartOpen j))).trans (D.radicand_restrict i j)

/-- The original affine open cover, presented by the spectra of its section rings. -/
noncomputable def cover : X.OpenCover :=
  { I₀ := X
    X := fun i ↦ Spec Γ(X, D.chartOpen i)
    f := fun i ↦ (D.chart_isAffine i).fromSpec
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      constructor
      · intro x
        refine ⟨x, ?_⟩
        change x ∈ Set.range ((D.chart_isAffine x).fromSpec)
        rw [(D.chart_isAffine x).range_fromSpec]
        exact D.mem x
      · intro i
        change IsOpenImmersion ((D.chart_isAffine i).fromSpec)
        infer_instance }

/-- The projection from a root chart to its affine open subscheme. -/
abbrev projection (i : X) := kummerAffineRootProjection n (D.radicand i : Γ(X, D.chartOpen i))

/-- The root chart over the original scheme. -/
noncomputable def chart (i : X) : Over X :=
  Over.mk (D.projection i ≫ (D.chart_isAffine i).fromSpec)

theorem isFiniteEtale_projection (i : X) (hn : 0 < n) (hnU : IsUnit (n : Γ(X, D.chartOpen i))) :
    IsFiniteEtale (D.projection i) :=
  isFiniteEtale_kummerAffineRootProjection hn hnU _ (D.radicand i).isUnit

variable [X.IsSeparated]

theorem overlap_isAffine (i j : X) : IsAffineOpen (D.overlapOpen i j) :=
  (IsSeparated.isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen (terminal.from X)
    (D.chartOpen i) (D.chartOpen j) (D.chart_isAffine i) (D.chart_isAffine j)).1

/-- The root chart on the intersection, using the frame of its first open. -/
noncomputable def pair (ij : X × X) : Over X :=
  Over.mk (kummerAffineRootProjection n (D.overlapRadicand ij.1 ij.2) ≫
    (D.overlap_isAffine ij.1 ij.2).fromSpec)

/-- The map of the overlap to its first root chart restricts coefficients. -/
noncomputable def inclusion (i j : X) : D.pair (i, j) ⟶ D.chart i :=
  Over.homMk (kummerAffineRootRestriction n (D.leftCoefficients i j) (D.radicand i)) (by
    change kummerAffineRootRestriction n (D.leftCoefficients i j) (D.radicand i) ≫
        D.projection i ≫ (D.chart_isAffine i).fromSpec =
      kummerAffineRootProjection n (D.overlapRadicand i j) ≫ (D.overlap_isAffine i j).fromSpec
    rw [← Category.assoc, ← (isPullback_kummerAffineRootRestriction n
      (D.leftCoefficients i j) (D.radicand i)).w, Category.assoc]
    exact congrArg (fun f ↦ kummerAffineRootProjection n (D.overlapRadicand i j) ≫ f)
      ((D.chart_isAffine i).map_fromSpec (D.overlap_isAffine i j)
        (homOfLE (inf_le_left : D.overlapOpen i j ≤ D.chartOpen i)).op))

/-- The second projection of the same overlap to the base chart. -/
abbrev otherProjection (i j : X) : (D.pair (i, j)).left ⟶ D.cover.X j :=
  kummerAffineRootProjection n (D.overlapRadicand i j) ≫
    Spec.map (CommRingCat.ofHom (D.rightCoefficients i j))

theorem isPullback_pair (i j : X) :
    IsPullback (D.inclusion i j).left (D.otherProjection i j)
      (D.projection i ≫ D.cover.f i) (D.cover.f j) := by
  have h : D.rightCoefficients i j (D.radicand j) =
      (D.transitionUnit i j : Γ(X, D.overlapOpen i j)) ^ n * D.overlapRadicand i j := by
    rw [transitionUnit_val]
    exact D.radicand_restrict i j
  exact (isPullback_kummerAffineOpenOverlap (D.chart_isAffine i) (D.chart_isAffine j) n
    (D.radicand i : Γ(X, D.chartOpen i)) (D.radicand j : Γ(X, D.chartOpen j))
    (D.transitionUnit i j) h).1

/-- The overlap map in the opposite frame, with both roots over the same
coefficient ring before reindexing the intersection. -/
noncomputable def swapFrame (i j : X) :=
  kummerAffineRootOverlapTransition n (D.overlapRadicand i j)
    (D.swapCoefficients i j (D.overlapRadicand j i)) (D.transitionUnit i j) (D.swapped_radical i j)

/-- The transition in the original category over the base. -/
noncomputable def transition (i j : X) : D.pair (i, j) ⟶ D.pair (j, i) :=
  Over.homMk ((D.swapFrame i j).hom ≫
    kummerAffineRootRestriction n (D.swapCoefficients i j) (D.overlapRadicand j i)) (by
    change ((D.swapFrame i j).hom ≫
        kummerAffineRootRestriction n (D.swapCoefficients i j) (D.overlapRadicand j i)) ≫
        kummerAffineRootProjection n (D.overlapRadicand j i) ≫ (D.overlap_isAffine j i).fromSpec =
      kummerAffineRootProjection n (D.overlapRadicand i j) ≫ (D.overlap_isAffine i j).fromSpec
    rw [Category.assoc, ← Category.assoc
      (kummerAffineRootRestriction n (D.swapCoefficients i j) (D.overlapRadicand j i)),
      ← (isPullback_kummerAffineRootRestriction n (D.swapCoefficients i j)
        (D.overlapRadicand j i)).w, Category.assoc]
    have hSwap : Spec.map (CommRingCat.ofHom (D.swapCoefficients i j)) ≫
        (D.overlap_isAffine j i).fromSpec = (D.overlap_isAffine i j).fromSpec := by
      let hle : D.overlapOpen i j ≤ D.overlapOpen j i :=
        le_of_eq (inf_comm (D.chartOpen i) (D.chartOpen j))
      change Spec.map (X.presheaf.map (homOfLE hle).op) ≫
        (D.overlap_isAffine j i).fromSpec = (D.overlap_isAffine i j).fromSpec
      exact (D.overlap_isAffine j i).map_fromSpec (D.overlap_isAffine i j) (homOfLE hle).op
    rw [hSwap, ← Category.assoc]
    exact congrArg (fun f ↦ f ≫ (D.overlap_isAffine i j).fromSpec)
      (kummerAffineRootOverlapTransition_projection n _ _ _ (D.swapped_radical i j)))

theorem transition_structure (i j : X) :
    (D.transition i j).left ≫ (D.inclusion j i).left ≫ D.projection j = D.otherProjection i j := by
  apply (cancel_mono ((D.chart_isAffine j).fromSpec)).mp
  have heq : (D.transition i j).left ≫ (D.inclusion j i).left ≫ (D.chart j).hom =
      D.otherProjection i j ≫ (D.chart_isAffine j).fromSpec := by
    rw [Over.w (D.inclusion j i), Over.w (D.transition i j)]
    exact (Over.w (D.inclusion i j)).symm.trans (D.isPullback_pair i j).w
  change (D.transition i j).left ≫ (D.inclusion j i).left ≫ D.projection j ≫
      (D.chart_isAffine j).fromSpec = D.otherProjection i j ≫ (D.chart_isAffine j).fromSpec at heq
  exact (Category.assoc _ _ _).trans ((congrArg (fun f ↦ (D.transition i j).left ≫ f)
    (Category.assoc (D.inclusion j i).left (D.projection j) (D.chart_isAffine j).fromSpec)).trans
    heq)

/-- The original overlap transition fixes the diagonal chart. -/
theorem transition_diagonal (i : X) : D.transition i i = 𝟙 (D.pair (i, i)) := by
  apply Over.OverMorphism.ext
  let R := Γ(X, D.overlapOpen i i)
  let a : R := D.overlapRadicand i i
  let g : R →+* R := D.swapCoefficients i i
  let e := kummerChangeFrameAlgEquiv n a (g a) (D.transitionUnit i i) (D.swapped_radical i i)
  have hg (r : R) : g r = r := (rO_irrel _ le_rfl r).trans (rO_refl r)
  have hMap : e.toRingHom.comp (kummerRootCoefficientMap n g a) = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro r
      change e (kummerRootCoefficientMap n g a (algebraMap R _ r)) = algebraMap R _ r
      rw [kummerRootCoefficientMap_algebraMap, e.commutes, hg]
    · change e (kummerRootCoefficientMap n g a (AdjoinRoot.root (Polynomial.X ^ n - C a))) =
        AdjoinRoot.root (Polynomial.X ^ n - C a)
      rw [kummerRootCoefficientMap_root]
      change kummerChangeFrameAlgEquiv n a (g a) (D.transitionUnit i i) (D.swapped_radical i i)
          (AdjoinRoot.root (Polynomial.X ^ n - C (g a))) = _
      rw [kummerChangeFrameAlgEquiv_root, transitionUnit_val, D.cocycle.refl, map_one, one_mul]
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n g a)) = 𝟙 _
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (e.toRingHom.comp (kummerRootCoefficientMap n g a))) = 𝟙 _
  rw [hMap]
  exact Spec.map_id _

end AffineKummerChartData

end EtaleFundamentalGroups.Kummer
