/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover

/-! Pulling back an affine open is the Cartesian square defined by its section algebra. -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem
    _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom
    {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
    (W : T.Opens) (hW : IsAffineOpen W) :
    let _ : Algebra R Γ(T, W) := Scheme.TwoAffineOpenCover.algebraOfHom t W
    ∃ g' : Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)) ⟶ Limits.pullback c t,
      IsPullback g' (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R Γ(T, W)))
          (Limits.pullback.snd c t)
        hW.fromSpec ∧
      g' ≫ Limits.pullback.fst c t = Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R
          Γ(T, W)) := by
  intro algebraStructure
  let b := specMap R Γ(T, W)
  let j := hW.fromSpec
  have hb : b = j ≫ t := specMap_algebraMap_eq_fromSpec_comp t hW
  let g' : Limits.pullback c b ⟶ Limits.pullback c t :=
    Limits.pullback.lift (Limits.pullback.fst c b) (Limits.pullback.snd c b ≫ j) (by
      rw [Category.assoc, ← hb, Limits.pullback.condition])
  have hf : g' ≫ Limits.pullback.fst c t = Limits.pullback.fst c b :=
    Limits.pullback.lift_fst _ _ _
  have hs : g' ≫ Limits.pullback.snd c t = Limits.pullback.snd c b ≫ j :=
    Limits.pullback.lift_snd _ _ _
  refine ⟨g', IsPullback.of_right (h₁₂ := Limits.pullback.fst c t) (v₁₃ := c) (h₂₂ := t)
    ?_ hs (IsPullback.of_hasPullback c t), hf⟩
  rw [hf, ← hb]
  exact IsPullback.of_hasPullback c b
