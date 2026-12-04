/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerLocalDeckScaling
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint

/-! # A cartesian chart on the actual pulled-back finite étale cover -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry TopologicalSpace CategoryTheory Limits

namespace EtaleFundamentalGroups.Kummer

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- A cartesian chart on the common relative cover is the same cartesian chart
on the actual categorical pullback to the fibre, including its deck maps. -/
theorem exists_cartesianChart_of_actualCoverPullback
    {T X S Z : Scheme.{u}} (g : X ⟶ T) (r : S ⟶ X) (W : FiniteEtale T)
    (p : Z ⟶ S) (b : Z ⟶ W.left) (hP : IsPullback p b (r ≫ g) W.hom)
    {A : Type*} (sc : A → (W ⟶ W)) (u : A → (Z ⟶ Z))
    (hu : ∀ a, u a ≫ p = p) (hs : ∀ a, u a ≫ b = b ≫ (sc a).left) :
    let fW := (FiniteEtale.pullback g).obj W
    ∃ b' : Z ⟶ fW.left, IsPullback p b' r fW.hom ∧
      ∀ a, u a ≫ b' = b' ≫ ((FiniteEtale.pullback g).map (sc a)).left := by
  intro fW
  have hComm : b ≫ W.hom = (p ≫ r) ≫ g := hP.w.symm.trans (Category.assoc _ _ _).symm
  let b' : Z ⟶ fW.left := pullback.lift b (p ≫ r) hComm
  have hF : b' ≫ pullback.fst W.hom g = b := pullback.lift_fst _ _ _
  have hS : b' ≫ fW.hom = p ≫ r := pullback.lift_snd _ _ _
  have hsquare : IsPullback fW.hom (pullback.fst W.hom g) g W.hom :=
    (IsPullback.of_hasPullback W.hom g).flip
  have hOuter : IsPullback p (b' ≫ pullback.fst W.hom g) (r ≫ g) W.hom := by
    rw [hF]
    exact hP
  refine ⟨b', hOuter.of_bot hS.symm hsquare, ?_⟩
  intro a
  let z := ((FiniteEtale.pullback g).map (sc a)).left
  have hz : z ≫ pullback.fst W.hom g = pullback.fst W.hom g ≫ (sc a).left :=
    pullback.lift_fst _ _ _
  have hz' : z ≫ fW.hom = fW.hom := Over.w (((FiniteEtale.pullback g).map (sc a)).hom)
  change u a ≫ b' = b' ≫ z
  apply hsquare.hom_ext
  · calc
      (u a ≫ b') ≫ fW.hom = u a ≫ p ≫ r := by rw [Category.assoc, hS]
      _ = (u a ≫ p) ≫ r := (Category.assoc _ _ _).symm
      _ = p ≫ r := congrArg (· ≫ r) (hu a)
      _ = (b' ≫ z) ≫ fW.hom := by rw [Category.assoc, hz', hS]
  · calc
      (u a ≫ b') ≫ pullback.fst W.hom g = u a ≫ b :=
        (Category.assoc _ _ _).trans (congrArg (u a ≫ ·) hF)
      _ = b ≫ (sc a).left := hs a
      _ = (b' ≫ pullback.fst W.hom g) ≫ (sc a).left := congrArg (· ≫ (sc a).left) hF.symm
      _ = b' ≫ (z ≫ pullback.fst W.hom g) :=
        (Category.assoc _ _ _).trans (congrArg (b' ≫ ·) hz.symm)
      _ = (b' ≫ z) ≫ pullback.fst W.hom g := (Category.assoc _ _ _).symm

/-- At the actual generic point of a geometric fibre, take the coefficient map
of a chart by applying the morphism on sections and then taking the generic germ. -/
theorem genericChartCoefficient_factors
    {X T : Scheme.{u}} [IsIntegral X] (g : X ⟶ T) (V : T.Opens) (hV : IsAffineOpen V)
    (hg : g (genericPoint X) ∈ V) [Nonempty (g ⁻¹ᵁ V)] :
    let f := (X.germToFunctionField (g ⁻¹ᵁ V)).hom.comp (g.app V).hom
    Spec.map (CommRingCat.ofHom f) ≫ hV.fromSpec = X.fromSpecStalk (genericPoint X) ≫ g := by
  intro f
  let x := genericPoint X
  have hG : CommRingCat.ofHom f = T.presheaf.germ V (g x) hg ≫ g.stalkMap x := by
    exact (g.germ_stalkMap V x hg).symm
  rw [hG, Spec.map_comp, Category.assoc]
  change Spec.map (g.stalkMap x) ≫ hV.fromSpecStalk hg = X.fromSpecStalk x ≫ g
  rw [hV.fromSpecStalk_eq_fromSpecStalk]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk g (x := x)

end EtaleFundamentalGroups.Kummer
