/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiAffineFlatBaseChange

/-!
# Affinization commutes with flat affine base change

The qcqs theorem on sections gives an actual pushout square of global
sections. Applying `Spec` and cancelling the affine base square proves
that the canonical affinization map commutes with the given base change.
-/


@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
variable [IsAffine S] [IsAffine T] [QuasiCompact f] [QuasiSeparated f] [Flat g]

omit [QuasiSeparated f] in
include f in
private theorem compact_of_qcqs : CompactSpace X where
  isCompact_univ := f.isCompact_preimage (isAffineOpen_top S).isCompact

omit [QuasiCompact f] in
include f in
private theorem quasiSeparated_of_qcqs : QuasiSeparatedSpace X :=
  isQuasiSeparated_univ_iff.mp (f.isQuasiSeparated_preimage (isAffineOpen_top S).isQuasiSeparated)

/-- The actual maps on global sections form a pushout after flat affine
base change of a qcqs morphism. -/
theorem isPushout_pullback_appTop_of_flat :
    IsPushout f.appTop g.appTop (pullback.fst f g).appTop
      (pullback.snd f g).appTop := by
  let : CompactSpace X := compact_of_qcqs f
  let : QuasiSeparatedSpace X := quasiSeparated_of_qcqs f
  exact isPushout_appTop_of_flat (IsPullback.of_hasPullback f g)

/-- The canonical affinization morphism is compatible with flat affine
base change, as an actual cartesian square. -/
theorem isPullback_pullback_toSpecΓ_of_flat :
    IsPullback (pullback f g).toSpecΓ (pullback.fst f g)
      (Spec.map (pullback.fst f g).appTop) X.toSpecΓ := by
  let : CompactSpace X := compact_of_qcqs f
  let : QuasiSeparatedSpace X := quasiSeparated_of_qcqs f
  exact isPullback_toSpecΓ_of_flat (IsPullback.of_hasPullback f g)

end AlgebraicGeometry
