/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Nyll.SchemeTheory.FiniteEtale.Geometry
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceExactness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps

/-!
# A connected finite etale cover with a fibre section

Extend a section over an arbitrary field-valued fibre to a geometric
fibre. The Stacks comparison then identifies the original cover with
the pullback of its Stein image, without a closure assumption on the field.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A connected finite etale cover admitting a section over one field-valued
fibre is the actual pullback of its relative normalization over the base. -/
theorem isIso_steinComparison_of_fiber_section
    {Y X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f]
    [GeometricallyConnected f] (g : Y ⟶ X) [IsFiniteEtale g] [ConnectedSpace Y]
    {K : Type u} [Field K] (s : Spec (CommRingCat.of K) ⟶ S)
    (a : Limits.pullback f s ⟶ Y) (ha : a ≫ g = Limits.pullback.fst f s) :
    IsIso (steinComparison f ⟨inferInstance, inferInstance, inferInstance⟩ g) := by
  let t := (Spec (.of K)).algClosedPoint (IsLocalRing.closedPoint K)
  let s' : GeometricPoint S := t.map s
  let P := Limits.pullback f s'.hom
  have : ConnectedSpace ↥P :=
    connectedSpace_pullback_geometricPoint_of_geometricallyConnected f s'
  let z := P.algClosedPoint (Classical.arbitrary P)
  let p : P ⟶ X := Limits.pullback.fst f s'.hom
  let q : P ⟶ Limits.pullback f s :=
    Limits.pullback.lift p (Limits.pullback.snd f s'.hom ≫ t.hom) (by
      rw [Category.assoc]
      exact Limits.pullback.condition (f := f) (g := s'.hom))
  let σ : P ⟶ Limits.pullback g p :=
    Limits.pullback.lift (q ≫ a) (𝟙 P) (by
      rw [Category.assoc, ha, Category.id_comp]
      exact Limits.pullback.lift_fst _ _ _)
  exact isIso_steinComparison_of_section f ⟨inferInstance, inferInstance, inferInstance⟩
    g s' z σ (Limits.pullback.lift_snd _ _ _)

end AlgebraicGeometry.FiniteEtale
