/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Mathlib.GroupTheory.Index

/-! # The index of the geometric fundamental group of a finite étale cover -/

public section

open CategoryTheory CategoryTheory.PreGaloisCategory

universe u

namespace AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} [ConnectedSpace S] {K : Type u} [Field K] [IsSepClosed K]

/-- The map of a pointed connected finite étale cover is injective and its
image has index the rank at the given geometric point. -/
theorem fundamentalGroupHom_injective_and_index_eq_finrank
    (W : FiniteEtale S) [ConnectedSpace W.left] (x : Spec (.of K) ⟶ W.left) :
    Function.Injective (fundamentalGroupHom W.hom x) ∧
      (fundamentalGroupHom W.hom x).toMonoidHom.range.index =
        W.hom.finrank ((x ≫ W.hom) (IsLocalRing.closedPoint K)) := by
  let y := x ≫ W.hom
  let w : (fiber y).obj W := (fiberObjEquivHom y W).symm (Over.homMk x rfl)
  let : IsConnected W := isConnected_of_connectedSpace_left W
  let : MulAction.IsPretransitive π₁ᵉᵗ(y) ((fiber y).obj W) :=
    FiberFunctor.isPretransitive_of_isConnected (C := FiniteEtale S) (fiber y) W
  let e := fundamentalGroupEquivStabilizerOfLiftOverComposite W x
  refine ⟨fun a b hab => e.injective (Subtype.ext ?_), ?_⟩
  · exact (fundamentalGroupEquivStabilizerOfLift_coe W x a).trans
      (hab.trans (fundamentalGroupEquivStabilizerOfLift_coe W x b).symm)
  have hRange : (fundamentalGroupHom W.hom x).toMonoidHom.range =
      MulAction.stabilizer π₁ᵉᵗ(y) w := pointedFundamentalGroupHom_range_eq_stabilizer W x y rfl
  rw [hRange, MulAction.index_stabilizer_of_transitive]
  exact natCard_fiber_eq_finrank y W

end AlgebraicGeometry.FiniteEtale
