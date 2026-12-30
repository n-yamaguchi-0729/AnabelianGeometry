/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Determinants.PullbackDetIsoDetPullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoBaseChangeHomIsAffineHom
public import Nyll.SchemeTheory.Modules.Invertible.Determinant
public import Nyll.SchemeTheory.Modules.Functoriality.LocallyFreePushforwardFinite
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm

/-! # Base change for the normalized determinant -/

@[expose] public section

universe u

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)
open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.Limits

section Affine

variable {X T X' T' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}

theorem det_pushforward_baseChange (sq : IsPullback g' π' π ψ) [IsAffineHom π]
    {d : ℕ} {L : X.Modules} (line : IsInvertible L)
    (rank : IsLocallyFreeOfRank d ((pushforward π).obj L))
    {P : X'.Modules} (model : (Modules.pullback g').obj L ≅ P) :
    Nonempty ((Modules.pullback ψ).obj (det d ((pushforward π).obj L)) ≅
      det d ((pushforward π').obj P)) := by
  have := isIso_baseChangeHom_of_isAffineHom sq L line.exists_trivialization
  let comparison := asIso ((baseChangeNatTrans sq.w).app L) ≪≫ (pushforward π').mapIso model
  obtain ⟨e⟩ := nonempty_pullback_det_iso_det_pullback ψ d rank
  let eq := (sheafifiedExteriorPower T' d).mapIso comparison
  exact ⟨e ≪≫ eq⟩

theorem nonempty_pullback_normModule_iso_of_isAffineHom
    (sq : IsPullback g' π' π ψ) [IsAffineHom π] (d : ℕ) {L : X.Modules} (line : IsInvertible L)
    (rank : IsLocallyFreeOfRank d ((pushforward π).obj L))
    (unitRank : IsLocallyFreeOfRank d ((pushforward π).obj (𝟙_ X.Modules))) :
    Nonempty ((Modules.pullback ψ).obj (normModule π d L) ≅
      normModule π' d ((Modules.pullback g').obj L)) := by
  obtain ⟨a⟩ := det_pushforward_baseChange sq line rank (Iso.refl _)
  obtain ⟨b⟩ := det_pushforward_baseChange sq (IsInvertible.unit X) unitRank
    (pullbackTensorUnitObjIso g')
  obtain ⟨c⟩ := (isInvertible_det_of_isLocallyFreeOfRank unitRank).pullback_dual ψ
  rw [normModule_def, normModule_def]
  exact ⟨pullbackTensorObjIso ψ _ _ ≪≫ (a ⊗ᵢ (c ≪≫ dualCongr b))⟩

end Affine

theorem nonempty_pullback_normModule_iso
    {X Y X' Y' : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : Y, π.finrank y = d)
    (g : Y' ⟶ Y) (π' : X' ⟶ Y') (g' : X' ⟶ X) (sq : IsPullback g' π' π g)
    {L : X.Modules} (hL : IsInvertible L) :
    Nonempty ((Modules.pullback g).obj (normModule π d L) ≅
      normModule π' d ((Modules.pullback g').obj L)) :=
  nonempty_pullback_normModule_iso_of_isAffineHom sq d hL (hL.rank_pushforward π d hd)
    ((IsInvertible.unit X).rank_pushforward π d hd)

end AlgebraicGeometry.Scheme.Modules
