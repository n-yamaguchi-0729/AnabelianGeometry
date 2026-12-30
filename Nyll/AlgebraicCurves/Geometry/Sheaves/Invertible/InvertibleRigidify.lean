/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Rigidifying an invertible sheaf along a section -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {T P T' P' : Scheme.{u}}

/-- Transport a twist from the base through a commutative square. -/
noncomputable def baseTwistIso {q : P ⟶ T} {q' : P' ⟶ T'}
    {p : P' ⟶ P} {b : T' ⟶ T} (sq : p ≫ q = q' ≫ b) (L : P.Modules) (D : T.Modules) :
    (pullback p).obj (L ⊗ (pullback q).obj D) ≅
      (pullback p).obj L ⊗ (pullback q').obj ((pullback b).obj D) :=
  pullbackTensorObjIso p L _ ≪≫
    (tensorLeft _).mapIso ((Stacks.Modules.pullbackSquareIso b p q q' sq.symm).app D)

/-- Pulling a base twist back along a section recovers the original factor. -/
noncomputable def sectionFactorIso {σ : T ⟶ P} {q : P ⟶ T} (h : σ ≫ q = 𝟙 T) (D : T.Modules) :
    (pullback σ).obj ((pullback q).obj D) ≅ D :=
  (pullbackAlongFactorizationIso (𝟙 T) σ q h D).symm ≪≫ (pullbackId T).app D

/-- The isomorphism for twisting an invertible sheaf along a section. -/
noncomputable def sectionTwistIso {σ : T ⟶ P} {q : P ⟶ T} (h : σ ≫ q = 𝟙 T)
    (L : P.Modules) (D : T.Modules) :
    (pullback σ).obj (L ⊗ (pullback q).obj D) ≅ (pullback σ).obj L ⊗ D :=
  pullbackTensorObjIso σ _ _ ≪≫ (tensorLeft _).mapIso (sectionFactorIso h D)

theorem IsInvertible.rigidify
    {T P : Scheme.{u}} {σ : T ⟶ P} {q : P ⟶ T} (hσq : σ ≫ q = 𝟙 T) {L : P.Modules}
    (hL : Scheme.Modules.IsInvertible L) :
    Scheme.Modules.IsInvertible (Scheme.Modules.rigidify σ q L) ∧
      Nonempty ((Scheme.Modules.pullback σ).obj
        (Scheme.Modules.rigidify σ q L) ≅ 𝟙_ T.Modules) := by
  obtain ⟨inv, pairing⟩ := (hL.pullback σ).dual
  refine ⟨hL.tensor (inv.pullback q), pairing.map fun ev => ?_⟩
  exact sectionTwistIso hσq L _ ≪≫ ev

end AlgebraicGeometry.Scheme.Modules
