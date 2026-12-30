/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.OpenSubgroup

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Topology.Category.FinTopCat
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.GroupAction.Quotient
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategories.ContinuousActions
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.Comparison

/-!
# Finite limits and colimits of finite continuous actions

Stacks supplies closure of continuous actions under limits and colimits
via `CategoryTheory.continuous_closed_limits` and `CategoryTheory.continuous_closed_colimits`.
We use these instances for the forgetful and restriction functors of topological monoids.

This is the categorical exactness foundation used for Stacks Project,
Tag `0BMV`.
-/

@[expose] public section

universe u v w

noncomputable section

open CategoryTheory Limits
open scoped FintypeCatDiscrete

namespace CategoryTheory.ContAction

variable {G : Type v} [Monoid G] [TopologicalSpace G]

/-- The base point of the Stacks quotient action has precisely the given
open stabilizer, in any chosen universe of finite sets. -/
theorem exists_pretransitive_stabilizer_eq
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (U : OpenSubgroup H) :
    ∃ (X : ContAction FintypeCat.{w} H) (x : X.obj.V),
      MulAction.IsPretransitive H X.obj.V ∧ MulAction.stabilizer H x = U.toSubgroup := by
  let Q := quotientContAction U
  let X : ContAction FintypeCat.{w} H := quotientContActionSwitch U
  let e : X.obj.V ≃ (H ⧸ U.toSubgroup) := FintypeCat.uSwitchEquiv.{u, w} Q.obj.V
  let x : X.obj.V := e.symm (⟦1⟧ : H ⧸ U.toSubgroup)
  have : MulAction.IsPretransitive H Q.obj.V :=
    MulAction.isPretransitive_quotient H U.toSubgroup
  refine ⟨X, x, pretransitive_uSwitch (A := Q.obj), ?_⟩
  ext h
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun hx => ?_, fun hh => fixed_quotientSwitch U h hh⟩
  change FintypeCat.uSwitch.map (Q.obj.ρ h).asHom x = x at hx
  have hq : h • e x = e x :=
    (FintypeCat.uSwitchEquiv_naturality (Q.obj.ρ h).asHom x).trans (congrArg e hx)
  rw [show e x = (⟦1⟧ : H ⧸ U.toSubgroup) from e.apply_symm_apply _] at hq
  rw [← MulAction.stabilizer_quotient U.toSubgroup, MulAction.mem_stabilizer_iff]
  exact hq

/-- The finite-action carrier carries the action of the original object. -/
abbrev finiteCarrierMulAction (X : ContAction FintypeCat.{u} G) :
    MulAction G ((forget₂ (ContAction FintypeCat.{u} G) FintypeCat).obj X) :=
  inferInstanceAs <| MulAction G X.obj.V

attribute [local instance] finiteCarrierMulAction in
/-- Continuity on the finite carrier is the continuity of the original action. -/
theorem finiteCarrierContinuousSMul (X : ContAction FintypeCat.{u} G) :
    ContinuousSMul G ((forget₂ (ContAction FintypeCat.{u} G) FintypeCat).obj X) := by
  change ContinuousSMul G
    ((forget₂ (Action FintypeCat.{u} G) TopCat).obj X.obj)
  exact X.property

/-- Finite continuous actions of a topological monoid have finite limits. -/
noncomputable instance hasFiniteLimits :
    HasFiniteLimits (ContAction FintypeCat.{u} G) where
  out _ _ _ := inferInstance

/-- Finite continuous actions of a topological monoid have finite colimits. -/
noncomputable instance hasFiniteColimits :
    HasFiniteColimits (ContAction FintypeCat.{u} G) where
  out _ _ _ := inferInstance

/-- The inherited forgetful functor from finite continuous actions to finite
sets preserves finite limits. -/
noncomputable instance forgetPreservesFiniteLimits :
    PreservesFiniteLimits
      (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) where
  preservesFiniteLimits _ _ _ := by
    change PreservesLimitsOfShape _
      (ObjectProperty.ι
          (Action.IsContinuous (V := FintypeCat.{u}) (G := G)) ⋙
        Action.forget FintypeCat G)
    infer_instance

/-- The inherited forgetful functor from finite continuous actions to finite
sets preserves finite colimits. -/
noncomputable instance forgetPreservesFiniteColimits :
    PreservesFiniteColimits
      (forget₂ (ContAction FintypeCat.{u} G) FintypeCat) where
  preservesFiniteColimits _ _ _ := by
    change PreservesColimitsOfShape _
      (ObjectProperty.ι
          (Action.IsContinuous (V := FintypeCat.{u}) (G := G)) ⋙
        Action.forget FintypeCat G)
    infer_instance

/-- Restriction of finite continuous actions preserves finite limits. -/
noncomputable instance resPreservesFiniteLimits
    {H : Type w} [Monoid H] [TopologicalSpace H]
    (f : G →ₜ* H) :
    PreservesFiniteLimits (ContAction.res FintypeCat.{u} f) := by
  have : PreservesFiniteLimits
      (ContAction.res FintypeCat.{u} f ⋙
        ObjectProperty.ι
          (Action.IsContinuous (V := FintypeCat.{u}) (G := G))) := by
    change PreservesFiniteLimits
      (ObjectProperty.ι
          (Action.IsContinuous (V := FintypeCat.{u}) (G := H)) ⋙
        Action.res FintypeCat.{u} f.toMonoidHom)
    constructor
    intro J _ _
    apply Action.preservesLimitsOfShape_of_preserves
    change PreservesLimitsOfShape J
      (forget₂ (ContAction FintypeCat.{u} H) FintypeCat)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves
    (ContAction.res FintypeCat.{u} f)
    (ObjectProperty.ι
      (Action.IsContinuous (V := FintypeCat.{u}) (G := G)))

/-- Restriction of finite continuous actions preserves finite colimits. -/
noncomputable instance resPreservesFiniteColimits
    {H : Type w} [Monoid H] [TopologicalSpace H]
    (f : G →ₜ* H) :
    PreservesFiniteColimits (ContAction.res FintypeCat.{u} f) := by
  have : PreservesFiniteColimits
      (ContAction.res FintypeCat.{u} f ⋙
        ObjectProperty.ι
          (Action.IsContinuous (V := FintypeCat.{u}) (G := G))) := by
    change PreservesFiniteColimits
      (ObjectProperty.ι
          (Action.IsContinuous (V := FintypeCat.{u}) (G := H)) ⋙
        Action.res FintypeCat.{u} f.toMonoidHom)
    constructor
    intro J _ _
    apply Action.preservesColimitsOfShape_of_preserves
    change PreservesColimitsOfShape J
      (forget₂ (ContAction FintypeCat.{u} H) FintypeCat)
    infer_instance
  exact preservesFiniteColimits_of_reflects_of_preserves
    (ContAction.res FintypeCat.{u} f)
    (ObjectProperty.ι
      (Action.IsContinuous (V := FintypeCat.{u}) (G := G)))

end CategoryTheory.ContAction
