/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerTripleChart

/-! # The frame change on the native triple intersection -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
open Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

universe u

variable {X : Scheme.{u}} {n : ℕ} (D : AffineKummerChartData X n)

theorem tripleOpen_le_rotate (i j k : X) : D.tripleOpen i j k ≤ D.tripleOpen j k i := by
  have hi : D.tripleOpen i j k ≤ D.chartOpen i := inf_le_left.trans inf_le_left
  have hj : D.tripleOpen i j k ≤ D.chartOpen j := inf_le_left.trans inf_le_right
  have hk : D.tripleOpen i j k ≤ D.chartOpen k := inf_le_right.trans inf_le_right
  exact le_inf (le_inf hj hk) (le_inf hj hi)

/-- The restriction of coefficients under rotation of the three indices. -/
abbrev rotateCoefficients (i j k : X) : Γ(X, D.tripleOpen j k i) →+* Γ(X, D.tripleOpen i j k) :=
  rO (D.tripleOpen_le_rotate i j k)

/-- The transition unit of the first two frames, restricted to the triple intersection. -/
noncomputable def tripleFrameUnit (i j k : X) : Γ(X, D.tripleOpen i j k)ˣ :=
  (D.transitionUnit i j).map (D.tripleLeftCoefficients i j k).toMonoidHom

theorem tripleFrameUnit_val (i j k : X) :
    (D.tripleFrameUnit i j k : Γ(X, D.tripleOpen i j k)) =
      D.tripleLeftCoefficients i j k (D.transitionUnit i j : Γ(X, D.overlapOpen i j)) := rfl

theorem rotateRadicand (i j k : X) :
    D.rotateCoefficients i j k (D.tripleRadicand j k i) =
      (D.tripleFrameUnit i j k : Γ(X, D.tripleOpen i j k)) ^ n * D.tripleRadicand i j k := by
  have hRestrict (x : Γ(X, D.overlapOpen j i)) :
      D.rotateCoefficients i j k (D.tripleRightCoefficients j k i x) =
        D.tripleLeftCoefficients i j k (D.swapCoefficients i j x) :=
    (rO_rO _ _ x).trans (rO_rO _ _ x).symm
  calc
    D.rotateCoefficients i j k (D.tripleRadicand j k i) =
        D.rotateCoefficients i j k (D.tripleRightCoefficients j k i (D.overlapRadicand j i)) :=
      congrArg (D.rotateCoefficients i j k) (D.tripleRadicand_right j k i).symm
    _ = D.tripleLeftCoefficients i j k (D.swapCoefficients i j (D.overlapRadicand j i)) :=
      hRestrict _
    _ = (D.tripleFrameUnit i j k : Γ(X, D.tripleOpen i j k)) ^ n * D.tripleRadicand i j k := by
      rw [D.swapped_radical, map_mul, map_pow, D.tripleRadicand_left, D.tripleFrameUnit_val]

/-- The first to second frame change on the explicit affine triple chart. -/
noncomputable def tripleFrameTransition (i j k : X) : D.tripleRoot i j k ⟶ D.tripleRoot j k i :=
  (kummerAffineRootOverlapTransition n (D.tripleRadicand i j k)
    (D.rotateCoefficients i j k (D.tripleRadicand j k i))
    (D.tripleFrameUnit i j k) (D.rotateRadicand i j k)).hom ≫
  kummerAffineRootRestriction n (D.rotateCoefficients i j k) (D.tripleRadicand j k i)

variable [X.IsSeparated]

/-- Restricting the overlap frame change and changing the frame on the triple
root chart give the same morphism to the opposite overlap. -/
theorem tripleFrameTransition_comp_pair (i j k : X) :
    D.tripleToLeft i j k ≫ (D.transition i j).left =
      D.tripleFrameTransition i j k ≫ D.tripleToRight j k i := by
  let a := D.overlapRadicand j i
  let b := D.overlapRadicand i j
  let p := D.tripleRadicand i j k
  let q := D.tripleRadicand j k i
  let s := D.swapCoefficients i j
  let r := D.rotateCoefficients i j k
  let f := D.tripleLeftCoefficients i j k
  let g := D.tripleRightCoefficients j k i
  let F := kummerRootCoefficientMapTo n f b p (D.tripleRadicand_left i j k)
  let G := kummerRootCoefficientMapTo n g a q (D.tripleRadicand_right j k i)
  let E := kummerChangeFrameAlgEquiv n b (s a) (D.transitionUnit i j) (D.swapped_radical i j)
  let E' := kummerChangeFrameAlgEquiv n p (r q) (D.tripleFrameUnit i j k) (D.rotateRadicand i j k)
  have hMap : F.comp (E.toRingHom.comp (kummerRootCoefficientMap n s a)) =
      E'.toRingHom.comp ((kummerRootCoefficientMap n r q).comp G) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      change F (E (kummerRootCoefficientMap n s a (algebraMap Γ(X, D.overlapOpen j i) _ x))) =
        E' (kummerRootCoefficientMap n r q (G (algebraMap Γ(X, D.overlapOpen j i) _ x)))
      rw [kummerRootCoefficientMap_algebraMap, E.commutes]
      simp only [F, G, kummerRootCoefficientMapTo_algebraMap, kummerRootCoefficientMap_algebraMap]
      rw [E'.commutes]
      exact congrArg (algebraMap Γ(X, D.tripleOpen i j k) _)
        ((rO_rO _ _ x).trans (rO_rO _ _ x).symm)
    · change F (E (kummerRootCoefficientMap n s a (AdjoinRoot.root (Polynomial.X ^ n - C a)))) =
        E' (kummerRootCoefficientMap n r q (G (AdjoinRoot.root (Polynomial.X ^ n - C a))))
      have hE : E (AdjoinRoot.root (Polynomial.X ^ n - C (s a))) =
          algebraMap Γ(X, D.overlapOpen i j) _ (D.transitionUnit i j : Γ(X, D.overlapOpen i j)) *
            AdjoinRoot.root (Polynomial.X ^ n - C b) :=
        kummerChangeFrameAlgEquiv_root n _ _ _ (D.swapped_radical i j)
      have hE' : E' (AdjoinRoot.root (Polynomial.X ^ n - C (r q))) =
          algebraMap Γ(X, D.tripleOpen i j k) _
            (D.tripleFrameUnit i j k : Γ(X, D.tripleOpen i j k)) *
            AdjoinRoot.root (Polynomial.X ^ n - C p) :=
        kummerChangeFrameAlgEquiv_root n _ _ _ (D.rotateRadicand i j k)
      rw [kummerRootCoefficientMap_root, hE, map_mul]
      simp only [F, G, kummerRootCoefficientMapTo_root, kummerRootCoefficientMapTo_algebraMap,
        kummerRootCoefficientMap_root]
      rw [hE', D.tripleFrameUnit_val]
  change Spec.map (CommRingCat.ofHom F) ≫
        (Spec.map (CommRingCat.ofHom E.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n s a))) =
    (Spec.map (CommRingCat.ofHom E'.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n r q))) ≫
      Spec.map (CommRingCat.ofHom G)
  simp only [Category.assoc, ← Spec.map_comp]
  exact congrArg (fun u ↦ Spec.map (CommRingCat.ofHom u)) hMap

/-- The native triple transition agrees with the change of frame on the explicit root algebra. -/
theorem tripleRootIso_transition (i j k : X) :
    (D.tripleRootIso i j k).hom ≫
        (Scheme.Cover.relativeTripleTransition D.cover D.chart D.pair D.inclusion D.projection
          D.otherProjection D.isPullback_pair D.transition D.transition_structure i j k).left =
      D.tripleFrameTransition i j k ≫ (D.tripleRootIso j k i).hom := by
  let snd := pullback.snd (D.inclusion j k) (D.inclusion j i)
  let T : pullback (D.inclusion i j) (D.inclusion i k) ⟶
      pullback (D.inclusion j k) (D.inclusion j i) :=
    Scheme.Cover.relativeTripleTransition D.cover D.chart D.pair D.inclusion D.projection
      D.otherProjection D.isPullback_pair D.transition D.transition_structure i j k
  let : IsOpenImmersion (D.cover.f k) := by
    change IsOpenImmersion ((D.chart_isAffine k).fromSpec)
    infer_instance
  let : IsOpenImmersion (D.inclusion j k).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (D.isPullback_pair j k).flip
      inferInstance
  have hMono : Mono ((Over.forget X).map (D.inclusion j k)) := by
    change Mono (D.inclusion j k).left
    infer_instance
  let : Mono snd.left :=
    ((IsPullback.of_hasPullback (D.inclusion j k) (D.inclusion j i)).map
      (Over.forget X)).mono_snd_of_mono
      hMono
  have hFac : T.left ≫ snd.left =
      (pullback.fst (D.inclusion i j) (D.inclusion i k)).left ≫ (D.transition i j).left :=
    congrArg (fun h ↦ (Over.forget X).map h)
      (Scheme.Cover.relativeTripleTransition_fac D.cover D.chart D.pair D.inclusion D.projection
        D.otherProjection D.isPullback_pair D.transition D.transition_structure i j k)
  change (D.tripleRootIso i j k).hom ≫ T.left =
    D.tripleFrameTransition i j k ≫ (D.tripleRootIso j k i).hom
  apply (cancel_mono snd.left).mp
  let e := (D.tripleRootIso i j k).hom
  let e' := (D.tripleRootIso j k i).hom
  let fst := (pullback.fst (D.inclusion i j) (D.inclusion i k)).left
  calc
    (e ≫ T.left) ≫ snd.left = e ≫ T.left ≫ snd.left := Category.assoc _ _ _
    _ = e ≫ fst ≫ (D.transition i j).left := congrArg (fun f ↦ e ≫ f) hFac
    _ = (e ≫ fst) ≫ (D.transition i j).left := (Category.assoc _ _ _).symm
    _ = D.tripleToLeft i j k ≫ (D.transition i j).left :=
      congrArg (fun f ↦ f ≫ (D.transition i j).left) (D.tripleRootIso_hom_fst i j k)
    _ = D.tripleFrameTransition i j k ≫ D.tripleToRight j k i :=
      D.tripleFrameTransition_comp_pair i j k
    _ = D.tripleFrameTransition i j k ≫ e' ≫ snd.left :=
      congrArg (fun f ↦ D.tripleFrameTransition i j k ≫ f) (D.tripleRootIso_hom_snd j k i).symm
    _ = (D.tripleFrameTransition i j k ≫ e') ≫ snd.left := (Category.assoc _ _ _).symm

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
