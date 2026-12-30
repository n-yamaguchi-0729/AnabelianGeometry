/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # Connected fibres of a finite étale cover with smooth connected compactification -/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.PreGaloisCategory EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A smooth compactification with geometrically connected fibres makes the
literal fibre pullback of its finite étale open cover connected. -/
theorem isConnected_pullback_of_smoothCompactification
    {B : Scheme.{u}} {X U Y : Scheme.{u}} [ConnectedSpace U]
    (f : X ⟶ B) (j : U ⟶ X) (W : FiniteEtale U) [IsConnected W]
    (n : Y ⟶ X) (i : W.left ⟶ Y) [IsOpenImmersion i]
    (hi : i ≫ n = W.hom ≫ j)
    [Smooth (n ≫ f)] [GeometricallyConnected (n ≫ f)]
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ B)
    [ConnectedSpace (Limits.pullback s (j ≫ f) : Scheme)] :
    IsConnected ((FiniteEtale.pullback (Limits.pullback.snd s (j ≫ f))).obj W) := by
  let c := j ≫ f
  let b := Limits.pullback.snd s c
  let P := (FiniteEtale.pullback b).obj W
  let cY := n ≫ f
  let YK := Limits.pullback s cY
  let WK := Limits.pullback s (i ≫ cY)
  let e : Limits.pullback s (W.hom ≫ c) ≅ P.left :=
    (coefficientBaseChange_isPullback s c W.hom).flip.isoPullback
  have hbase : i ≫ cY = W.hom ≫ c := by
    change i ≫ n ≫ f = W.hom ≫ j ≫ f
    rw [← Category.assoc, hi, Category.assoc]
  let eW : WK ≅ P.left :=
    eqToIso (congrArg (fun v : W.left ⟶ B => Limits.pullback s v) hbase) ≪≫ e
  let : Nonempty W.left := (connectedSpace_left_of_isConnected W).toNonempty
  let : Nonempty P.left := pullback_obj_nonempty b W
  let : Nonempty WK :=
    ⟨eW.inv (Classical.choice (inferInstance : Nonempty P.left))⟩
  let η := Limits.pullback.fst s cY
  let : ConnectedSpace YK := GeometricallyConnected.connectedSpace_of_subsingleton η
  let : Smooth η := inferInstanceAs (Smooth (Limits.pullback.fst s cY))
  let : IsIntegral YK := isIntegral_of_smooth_of_preconnectedSpace η
  let jK := coefficientModelMap s cY i
  let : IsOpenImmersion jK := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from IsOpenImmersion))
    (coefficientBaseChange_isPullback s cY i).flip inferInstance
  let : IsIntegral WK := isIntegral_of_isOpenImmersion jK
  let : ConnectedSpace P.left := eW.hom.homeomorph.connectedSpace_iff.mp inferInstance
  exact isConnected_of_connectedSpace_left P

end AlgebraicGeometry.FiniteEtale
