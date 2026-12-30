module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricallyConnectedArithmeticCover

/-! # The specified arithmetic subgroup with its actual pointed cover model -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ] (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
  (U : OpenSubgroup π₁ᵉᵗ(x))

local notation "b" => Spec.algebraMap k E
local notation "aE" => Limits.pullback.snd b f
local notation "dE" => Limits.pullback.fst b f
local notation "xE" => arithmeticConstantFieldLift k E κ f x

/-- The chosen finite étale model of the prescribed open arithmetic
subgroup, retaining both projections and the original pointed inclusion. -/
structure PointedFiniteStageCover where
  /-- The actual cover over the specified finite constant field. -/
  cover : FiniteEtale (Limits.pullback b f)
  /-- The finite-stage cover is connected. -/
  connected : ConnectedSpace cover.left
  /-- The original chosen point lifted to the cover. -/
  point : Spec (.of Ω) ⟶ cover.left
  /-- The point lies above the chosen original constant-stage point. -/
  overStage : point ≫ cover.hom = xE
  /-- The projection to the original arithmetic point. -/
  overOriginal : point ≫ cover.hom ≫ aE = x
  /-- The original pointed fundamental group identifies with the specified subgroup. -/
  groupEquiv : π₁ᵉᵗ(point) ≃ₜ* U.toSubgroup
  /-- The equivalence is the actual pointed monodromy map on representatives. -/
  groupEquiv_apply : ∀ g : π₁ᵉᵗ(point),
    (groupEquiv g).val = pointedFundamentalGroupHom (cover.hom ≫ aE) point x overOriginal g
  /-- The model has geometrically connected fibre over the fixed algebraic closure. -/
  geometricConnected : ConnectedSpace ↑(Limits.pullback (Spec.algebraMap E κ) (cover.hom ≫ dE))

/-- Realize the specified open subgroup over its own constant field. -/
def pointedFiniteStageCoverOfOpenSubgroup
    [IsSepClosure E κ] [ConnectedSpace X] [GeometricallyConnected f]
    [QuasiCompact f] [QuasiSeparated f]
    (hU : U.toSubgroup.map (arithmeticFundamentalGroupHom k κ f x).toMonoidHom =
      E.fixingSubgroup) : PointedFiniteStageCover k κ E f x U := by
  apply Classical.choice
  obtain ⟨W, hW, y, hy, hyX, e, he, hgeom⟩ :=
    exists_geometricallyConnected_pointedCover_over_constantField k κ E f x U hU
  exact ⟨⟨W, hW, y, hy, hyX, e, he, hgeom⟩⟩

end AlgebraicGeometry.FiniteEtale
