/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerTripleTransition

/-! # The three-cycle of the root cover on its actual triple intersections -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
open Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

universe u

variable {X : Scheme.{u}} {n : ℕ} (D : AffineKummerChartData X n)

/-- The actual coordinate algebra of a triple intersection in its first frame. -/
abbrev tripleRing (i j k : X) := AdjoinRoot (Polynomial.X ^ n - C (D.tripleRadicand i j k))

/-- The transition homomorphism, in the contravariant direction of coordinates. -/
noncomputable def tripleFrameRingHom (i j k : X) : D.tripleRing j k i →+* D.tripleRing i j k :=
  (kummerChangeFrameAlgEquiv n (D.tripleRadicand i j k)
    (D.rotateCoefficients i j k (D.tripleRadicand j k i))
    (D.tripleFrameUnit i j k) (D.rotateRadicand i j k)).toRingHom.comp
    (kummerRootCoefficientMap n (D.rotateCoefficients i j k) (D.tripleRadicand j k i))

theorem tripleFrameRingHom_algebraMap (i j k : X) (r : Γ(X, D.tripleOpen j k i)) :
    D.tripleFrameRingHom i j k (algebraMap Γ(X, D.tripleOpen j k i) (D.tripleRing j k i) r) =
      algebraMap Γ(X, D.tripleOpen i j k) (D.tripleRing i j k) (D.rotateCoefficients i j k r) := by
  let e := kummerChangeFrameAlgEquiv n (D.tripleRadicand i j k)
    (D.rotateCoefficients i j k (D.tripleRadicand j k i))
    (D.tripleFrameUnit i j k) (D.rotateRadicand i j k)
  change e (kummerRootCoefficientMap n (D.rotateCoefficients i j k) (D.tripleRadicand j k i)
      (algebraMap Γ(X, D.tripleOpen j k i) (D.tripleRing j k i) r)) = _
  rw [kummerRootCoefficientMap_algebraMap]
  exact e.commutes (D.rotateCoefficients i j k r)

theorem tripleFrameRingHom_root (i j k : X) :
    D.tripleFrameRingHom i j k (AdjoinRoot.root (Polynomial.X ^ n - C (D.tripleRadicand j k i))) =
      algebraMap Γ(X, D.tripleOpen i j k) (D.tripleRing i j k) (D.tripleFrameUnit i j k) *
        AdjoinRoot.root (Polynomial.X ^ n - C (D.tripleRadicand i j k)) := by
  let e := kummerChangeFrameAlgEquiv n (D.tripleRadicand i j k)
    (D.rotateCoefficients i j k (D.tripleRadicand j k i))
    (D.tripleFrameUnit i j k) (D.rotateRadicand i j k)
  change e (kummerRootCoefficientMap n (D.rotateCoefficients i j k) (D.tripleRadicand j k i)
    (AdjoinRoot.root (Polynomial.X ^ n - C (D.tripleRadicand j k i)))) = _
  rw [kummerRootCoefficientMap_root]
  exact kummerChangeFrameAlgEquiv_root n _ _ _ (D.rotateRadicand i j k)

private theorem tripleFrameUnits_cycle (i j k : X) :
    D.rotateCoefficients i j k (D.rotateCoefficients j k i (D.tripleFrameUnit k i j)) *
        D.rotateCoefficients i j k (D.tripleFrameUnit j k i) * D.tripleFrameUnit i j k = 1 := by
  let W := D.tripleOpen i j k
  have hi : W ≤ D.chartOpen i := inf_le_left.trans inf_le_left
  have hj : W ≤ D.chartOpen j := inf_le_left.trans inf_le_right
  have hk : W ≤ D.chartOpen k := inf_le_right.trans inf_le_right
  have hij : W ≤ D.overlapOpen i j := le_inf hi hj
  have hjk : W ≤ D.overlapOpen j k := le_inf hj hk
  have hki : W ≤ D.overlapOpen k i := le_inf hk hi
  have hik : W ≤ D.overlapOpen i k := le_inf hi hk
  have hii : W ≤ D.overlapOpen i i := le_inf hi hi
  have h₁ := D.cocycle.cocycle_le i j k hij hjk hik
  have h₂ := D.cocycle.cocycle_le i k i hik hki hii
  rw [D.cocycle.refl, map_one] at h₂
  simp only [tripleFrameUnit_val, transitionUnit_val, rotateCoefficients, tripleLeftCoefficients,
    rO_rO]
  change rO hki (D.cocycle.u k i) * rO hjk (D.cocycle.u j k) * rO hij (D.cocycle.u i j) = 1
  calc
    rO hki (D.cocycle.u k i) * rO hjk (D.cocycle.u j k) * rO hij (D.cocycle.u i j) =
        rO hij (D.cocycle.u i j) * rO hjk (D.cocycle.u j k) * rO hki (D.cocycle.u k i) := by ac_rfl
    _ = rO hik (D.cocycle.u i k) * rO hki (D.cocycle.u k i) :=
      congrArg (fun x ↦ x * rO hki (D.cocycle.u k i)) h₁
    _ = 1 := h₂

private theorem rotateCoefficients_cycle (i j k : X) (r : Γ(X, D.tripleOpen i j k)) :
    D.rotateCoefficients i j k (D.rotateCoefficients j k i (D.rotateCoefficients k i j r)) = r := by
  simp only [rotateCoefficients, rO_rO]
  exact rO_refl r

/-- The three successive frame changes compose to the identity on the actual root algebra. -/
theorem tripleFrameRingHom_cycle (i j k : X) :
    (D.tripleFrameRingHom i j k).comp
      ((D.tripleFrameRingHom j k i).comp (D.tripleFrameRingHom k i j)) = RingHom.id _ := by
  let R := Γ(X, D.tripleOpen i j k)
  let B := D.tripleRing i j k
  let F := D.tripleFrameRingHom i j k
  let G := D.tripleFrameRingHom j k i
  let H := D.tripleFrameRingHom k i j
  let z : B := AdjoinRoot.root (Polynomial.X ^ n - C (D.tripleRadicand i j k))
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    change F (G (H (algebraMap R B r))) = algebraMap R B r
    let rki : Γ(X, D.tripleOpen k i j) := D.rotateCoefficients k i j r
    let rjk : Γ(X, D.tripleOpen j k i) := D.rotateCoefficients j k i rki
    calc
      F (G (H (algebraMap R B r))) =
          F (G (algebraMap Γ(X, D.tripleOpen k i j) (D.tripleRing k i j) rki)) :=
        congrArg (fun x ↦ F (G x)) (D.tripleFrameRingHom_algebraMap k i j r)
      _ = F (algebraMap Γ(X, D.tripleOpen j k i) (D.tripleRing j k i) rjk) :=
        congrArg (fun x ↦ F x) (D.tripleFrameRingHom_algebraMap j k i rki)
      _ = algebraMap R B (D.rotateCoefficients i j k rjk) :=
        D.tripleFrameRingHom_algebraMap i j k rjk
      _ = algebraMap R B r := congrArg (algebraMap R B) (D.rotateCoefficients_cycle i j k r)
  · change F (G (H z)) = z
    simp only [F, G, H, z, tripleFrameRingHom_root, map_mul, tripleFrameRingHom_algebraMap]
    let a : R := D.rotateCoefficients i j k (D.rotateCoefficients j k i (D.tripleFrameUnit k i j))
    let b : R := D.rotateCoefficients i j k (D.tripleFrameUnit j k i)
    let c : R := D.tripleFrameUnit i j k
    change algebraMap R B a * (algebraMap R B b * (algebraMap R B c * z)) = z
    calc
      algebraMap R B a * (algebraMap R B b * (algebraMap R B c * z)) =
          algebraMap R B (a * b * c) * z := by simp only [map_mul, mul_assoc]
      _ = z := by rw [D.tripleFrameUnits_cycle i j k, map_one, one_mul]

theorem tripleFrameTransition_specMap (i j k : X) :
    D.tripleFrameTransition i j k = Spec.map (CommRingCat.ofHom (D.tripleFrameRingHom i j k)) := by
  let e := kummerChangeFrameAlgEquiv n (D.tripleRadicand i j k)
    (D.rotateCoefficients i j k (D.tripleRadicand j k i))
    (D.tripleFrameUnit i j k) (D.rotateRadicand i j k)
  let f := kummerRootCoefficientMap n (D.rotateCoefficients i j k) (D.tripleRadicand j k i)
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom f) =
    Spec.map (CommRingCat.ofHom (e.toRingHom.comp f))
  exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom e.toRingHom)).symm

theorem tripleFrameTransition_cycle (i j k : X) :
    D.tripleFrameTransition i j k ≫ D.tripleFrameTransition j k i ≫ D.tripleFrameTransition k i j =
      𝟙 (D.tripleRoot i j k) := by
  rw [D.tripleFrameTransition_specMap i j k, D.tripleFrameTransition_specMap j k i,
    D.tripleFrameTransition_specMap k i j, ← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((D.tripleFrameRingHom i j k).comp
    ((D.tripleFrameRingHom j k i).comp (D.tripleFrameRingHom k i j)))) = _
  rw [D.tripleFrameRingHom_cycle i j k]
  exact Spec.map_id _

variable [X.IsSeparated]

/-- The transition on the native triple pullback, with both pullbacks written explicitly. -/
noncomputable def nativeTripleTransition (i j k : X) :
    pullback (D.inclusion i j) (D.inclusion i k) ⟶ pullback (D.inclusion j k) (D.inclusion j i) :=
  Scheme.Cover.relativeTripleTransition D.cover D.chart D.pair D.inclusion D.projection
    D.otherProjection D.isPullback_pair D.transition D.transition_structure i j k

/-- The cycle equation on the native pullbacks in `Over X`. -/
theorem nativeTripleTransition_cycle (i j k : X) :
    D.nativeTripleTransition i j k ≫ D.nativeTripleTransition j k i ≫
      D.nativeTripleTransition k i j =
      𝟙 (pullback (D.inclusion i j) (D.inclusion i k)) := by
  apply Over.OverMorphism.ext
  let e := (D.tripleRootIso i j k).hom
  let e' := (D.tripleRootIso j k i).hom
  let e'' := (D.tripleRootIso k i j).hom
  let t := (D.nativeTripleTransition i j k).left
  let t' := (D.nativeTripleTransition j k i).left
  let t'' := (D.nativeTripleTransition k i j).left
  have h : e ≫ t = D.tripleFrameTransition i j k ≫ e' := D.tripleRootIso_transition i j k
  have h' : e' ≫ t' = D.tripleFrameTransition j k i ≫ e'' := D.tripleRootIso_transition j k i
  have h'' : e'' ≫ t'' = D.tripleFrameTransition k i j ≫ e := D.tripleRootIso_transition k i j
  let : IsIso e := inferInstanceAs (IsIso (D.tripleRootIso i j k).hom)
  change t ≫ t' ≫ t'' = 𝟙 _
  apply (cancel_epi e).mp
  calc
    e ≫ t ≫ t' ≫ t'' = D.tripleFrameTransition i j k ≫ D.tripleFrameTransition j k i ≫
        D.tripleFrameTransition k i j ≫ e := by
      rw [reassoc_of% h, reassoc_of% h', h'']
    _ = e ≫ 𝟙 _ := by
      simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
        congrArg (fun f ↦ f ≫ e) (D.tripleFrameTransition_cycle i j k)

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
