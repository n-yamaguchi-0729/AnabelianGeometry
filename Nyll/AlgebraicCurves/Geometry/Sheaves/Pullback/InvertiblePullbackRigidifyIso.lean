/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRigidify

/-! # Pulling back rigidifications -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.nonempty_pullback_rigidify_iso
    {T P T' P' : Scheme.{u}} {σ : T ⟶ P} {q : P ⟶ T} {σ' : T' ⟶ P'} {q' : P' ⟶ T'}
    (ψ : T' ⟶ T) (Ψ : P' ⟶ P) (hσ : σ' ≫ Ψ = ψ ≫ σ) (hq : Ψ ≫ q = q' ≫ ψ)
    {L : P.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty ((Scheme.Modules.pullback Ψ).obj (Scheme.Modules.rigidify σ q L) ≅
      Scheme.Modules.rigidify σ' q' ((Scheme.Modules.pullback Ψ).obj L)) := by
  let e := (Stacks.Modules.pullbackSquareIso Ψ ψ σ σ' hσ).app L
  refine (IsInvertible.pullback_dual ψ (hL.pullback σ)).map fun d => ?_
  exact baseTwistIso hq L (Scheme.Modules.tensorDual ((Scheme.Modules.pullback σ).obj L)) ≪≫
    (tensorLeft _).mapIso ((Scheme.Modules.pullback q').mapIso (d ≪≫ dualMapIso e))

end AlgebraicGeometry.Scheme.Modules
