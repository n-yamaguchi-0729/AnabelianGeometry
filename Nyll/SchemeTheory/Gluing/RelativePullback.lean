/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Gluing.RelativeOverlap
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Nyll.SchemeTheory.Gluing.CoefficientCover

/-!
# Scheme gluing after actual pullback equations

Once the diagonal and triple relations have been proved after a base
change, the transported cartesian overlap maps form actual scheme gluing
data. We construct the cyclic map by its two overlap projections.
The inverse-limit consumer supplies both relations using actual eventual
equality, with no equality-reflection assumption on the limit projection.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Cover

variable {B S B' : Scheme.{u}} (𝒰 : S.OpenCover)
variable (A : 𝒰.I₀ → Over B) (V : 𝒰.I₀ × 𝒰.I₀ → Over B)
variable (d : ∀ i j : 𝒰.I₀, V (i, j) ⟶ A i)
variable (y : ∀ i : 𝒰.I₀, (A i).left ⟶ 𝒰.X i)
variable (ℓ : ∀ i j : 𝒰.I₀, (V (i, j)).left ⟶ 𝒰.X j)
variable (hV : ∀ i j : 𝒰.I₀, IsPullback (d i j).left (ℓ i j) (y i ≫ 𝒰.f i) (𝒰.f j))
variable (t : ∀ i j : 𝒰.I₀, V (i, j) ⟶ V (j, i))
variable (ht : ∀ i j : 𝒰.I₀, (t i j).left ≫ (d j i).left ≫ y j = ℓ i j)
variable (ψ : B' ⟶ B)
variable (hdiag : ∀ i : 𝒰.I₀,
  (Over.pullback ψ).map (t i i) = 𝟙 ((Over.pullback ψ).obj (V (i, i))))
variable (hcycle : ∀ i j k : 𝒰.I₀,
  (Over.pullback ψ).map
      (relativeTripleTransition 𝒰 A V d y ℓ hV t ht i j k ≫
        relativeTripleTransition 𝒰 A V d y ℓ hV t ht j k i ≫
          relativeTripleTransition 𝒰 A V d y ℓ hV t ht k i j) =
    𝟙 ((Over.pullback ψ).obj (relativeTriple 𝒰 A V d i j k)))

/-- Actual relative gluing data after the diagonal and triple equations
have been established by pullback. -/
def relativeGlueDataOfPullbackEquations : Scheme.GlueData.{u} := by
  let F : Over B ⥤ Scheme.{u} := relativeRecoveryFunctor ψ
  have : ∀ i j : 𝒰.I₀, Mono (d i j) :=
    relativeOverlapInclusion_mono 𝒰 A V d y ℓ hV
  have : ∀ i : 𝒰.I₀, IsIso (d i i) :=
    relativeOverlapInclusion_isIso 𝒰 A V d y ℓ hV
  have hopen (i j : 𝒰.I₀) : IsOpenImmersion (F.map (d i j)) := by
    have : IsOpenImmersion (d i j).left :=
      relativeOverlapInclusion_isOpenImmersion 𝒰 A V d y ℓ hV i j
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (overCoefficientPullback_isPullback ψ (d i j)).flip inferInstance
  have hd (i : 𝒰.I₀) : F.map (t i i) = 𝟙 (F.obj (V (i, i))) :=
    congrArg (fun m ↦ (Over.forget B').map m) (hdiag i)
  have hc (i j k : 𝒰.I₀) :
      F.map (relativeTripleTransition 𝒰 A V d y ℓ hV t ht i j k ≫
        relativeTripleTransition 𝒰 A V d y ℓ hV t ht j k i ≫
          relativeTripleTransition 𝒰 A V d y ℓ hV t ht k i j) =
        𝟙 (F.obj (relativeTriple 𝒰 A V d i j k)) :=
    congrArg (fun m ↦ (Over.forget B').map m) (hcycle i j k)
  let cmp (i j k : 𝒰.I₀) := PreservesPullback.iso F (d i j) (d i k)
  let turn (i j k : 𝒰.I₀) := F.map (relativeTripleTransition 𝒰 A V d y ℓ hV t ht i j k)
  let rotate (i j k : 𝒰.I₀) :=
    pullback.lift (f := F.map (d j k)) (g := F.map (d j i))
      ((cmp i j k).inv ≫ turn i j k ≫ F.map (pullback.fst (d j k) (d j i)))
      ((cmp i j k).inv ≫ turn i j k ≫ F.map (pullback.snd (d j k) (d j i)))
      (by simp only [Category.assoc, ← F.map_comp, pullback.condition])
  have rotate_cmp (i j k : 𝒰.I₀) :
      (cmp i j k).hom ≫ rotate i j k = turn i j k ≫ (cmp j k i).hom := by
    apply pullback.hom_ext <;>
      simp only [rotate, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Iso.hom_inv_id_assoc, cmp, PreservesPullback.iso_hom_fst, PreservesPullback.iso_hom_snd]
  exact
    { J := 𝒰.I₀
      U := fun i ↦ F.obj (A i)
      V := fun ij ↦ F.obj (V ij)
      f := fun i j ↦ F.map (d i j)
      f_mono := fun i j ↦ preserves_mono_of_preservesLimit F (d i j)
      f_id := fun i ↦ inferInstanceAs (IsIso (F.map (d i i)))
      t := fun i j ↦ F.map (t i j)
      t_id := hd
      t' := rotate
      t_fac := by
        intro i j k
        rw [← cancel_epi (cmp i j k).hom, ← Category.assoc, rotate_cmp]
        dsimp only [cmp, turn]
        rw [Category.assoc, PreservesPullback.iso_hom_snd, ← F.map_comp,
          relativeTripleTransition_fac, F.map_comp, ← Category.assoc
            (PreservesPullback.iso F (d i j) (d i k)).hom, PreservesPullback.iso_hom_fst]
      cocycle := by
        intro i j k
        rw [← cancel_epi (cmp i j k).hom]
        simp only [reassoc_of% (rotate_cmp i j k),
          reassoc_of% (rotate_cmp j k i), rotate_cmp k i j, Category.comp_id]
        simp only [turn, ← CategoryTheory.Functor.map_comp_assoc, hc, Category.id_comp]
      f_open := hopen }

end AlgebraicGeometry.Scheme.Cover
