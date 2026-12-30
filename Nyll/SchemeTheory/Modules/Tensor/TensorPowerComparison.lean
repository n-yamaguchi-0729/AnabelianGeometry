/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers

/-! # Comparison of iterated tensor products

A family whose transition appends a fixed factor admits a comparison
with the corresponding shifted powers. The source family can come from
left tensoring, pullback, or taking a subsequence of multiples.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Apply a change of coefficients at each factor. -/
def tensorPowMapIso {L₁ L₂ : X.Modules} (e : L₁ ≅ L₂) :
    (n : ℕ) → (L₁.tensorPow n ≅ L₂.tensorPow n) :=
  Nat.rec (motive := fun n => L₁.tensorPow n ≅ L₂.tensorPow n)
    (Iso.refl _) (fun _ iso => tensorIso iso e)

/-- Transport along the monoidal comparison for inverse image. -/
def pullbackTensorPowIso {Y : Scheme.{u}} (c : X ⟶ Y) (L : Y.Modules) :
    (n : ℕ) → ((Modules.pullback c).obj (L.tensorPow n) ≅
      ((Modules.pullback c).obj L).tensorPow n) :=
  compareTensorPowers (fun n => (Modules.pullback c).obj (L.tensorPow n))
    ((Modules.pullback c).obj L).tensorPow ((Modules.pullback c).obj L) (pullbackTensorUnitObjIso c)
    (fun n => pullbackTensorObjIso c (L.tensorPow n) L)
    (fun _ iso => whiskerRightIso iso ((Modules.pullback c).obj L))

end AlgebraicGeometry.Scheme.Modules
