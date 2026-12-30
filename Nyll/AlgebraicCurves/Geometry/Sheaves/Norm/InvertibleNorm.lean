/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Functoriality.LocallyFreePushforwardFinite
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageIsoTensorUnit
public import Nyll.SchemeTheory.Modules.Invertible.Determinant
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Determinant lines of finite flat pushforwards -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
  (d : ℕ) (hd : ∀ y : Y, π.finrank y = d)

include hd

theorem IsInvertible.rank_pushforward {L : X.Modules} (hL : IsInvertible L) :
    IsLocallyFreeOfRank d ((Modules.pushforward π).obj L) :=
  isLocallyFreeOfRank_pushforward_of_isFinite_of_flat_of_locallyTrivialOver π d hd L
    (hL.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite π)

theorem IsInvertible.det_pushforward {L : X.Modules} (hL : IsInvertible L) :
    IsInvertible (det d ((Modules.pushforward π).obj L)) :=
  isInvertible_det_of_isLocallyFreeOfRank (hL.rank_pushforward π d hd)

theorem IsInvertible.normModule {L : X.Modules} (hL : IsInvertible L) :
    IsInvertible (Modules.normModule π d L) := by
  rw [normModule_def]
  exact (hL.det_pushforward π d hd).tensor
    ((IsInvertible.unit X).det_pushforward π d hd).dual.1

end AlgebraicGeometry.Scheme.Modules
