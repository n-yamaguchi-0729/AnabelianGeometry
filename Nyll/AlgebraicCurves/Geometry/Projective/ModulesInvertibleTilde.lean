/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.Quasicoherent.LocallyFreeTilde

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.InvertibleModules

/-! # Invertible modules on affine schemes -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

open scoped TensorProduct

theorem tilde_line {R : CommRingCat.{u}} (P : ModuleCat.{u} R) [Module.Invertible R P] :
    IsInvertible (tilde P) :=
  (isLocallyFreeOfRank_one_iff_isInvertible _).mp
    (isLocallyFreeOfRank_tilde P 1 fun K _ _ => Module.Invertible.finrank_eq_one K (K ⊗[R] P))

theorem isInvertible_tilde_of_projective_rankOne {R :
  CommRingCat.{u}} (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P]
    (hrk : ∀ (K : Type u) [Field K] [Algebra R K], Module.finrank K (K ⊗[R] P) = 1) :
    Scheme.Modules.IsInvertible (tilde P) :=
  by
    have := Module.Invertible.of_projective_of_forall_finrank_eq_one (A := R) P hrk
    exact tilde_line P

end AlgebraicGeometry.Scheme.Modules
