/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.RestrictedComparison
public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit
public import Nyll.GaloisCohomology.Kummer.Concrete.ContinuousRootCocycleLifting

/-! # Continuous representations on prime-power Tate modules -/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace TateModule

open ProCGroups

variable (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]

attribute [local instance] FullTateModule.torsionLevelTopology

local instance (n : ℕ+) : DiscreteTopology (torsionLevel M n) := ⟨rfl⟩

/-- Continuity into the original Tate module follows from locally constant torsion values. -/
theorem continuous_of_locallyConstant_coordinates
    {X : Type} [TopologicalSpace X] (f : X → TateModule p M)
    (hf : ∀ n : ℕ, IsLocallyConstant (fun x => (f x).val n)) : Continuous f := by
  let e := restrictedHomeomorph M p
  have hc : Continuous (fun x => e (f x)) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro n
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact ((hf (Submonoid.log n)).eventually_eq x).mono (fun _ h => Subtype.ext h)
  have heq : f = fun x => e.symm (e (f x)) :=
    funext (fun x => (e.symm_apply_apply (f x)).symm)
  rw [heq]
  exact e.symm.continuous.comp hc

/-- Each actual torsion coordinate of the Tate module is locally constant. -/
theorem isLocallyConstant_coordinate (n : ℕ) :
    IsLocallyConstant (fun x : TateModule p M => x.val n) := by
  let positivePrime : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let e := restrictedHomeomorph M p
  let pr := RestrictedTateModule.projection M (Submonoid.powers positivePrime)
    (Submonoid.pow positivePrime n)
  have hc : IsLocallyConstant (fun x => pr (e x)) :=
    (IsLocallyConstant.iff_continuous _).mpr
      ((RestrictedTateModule.continuous_projection M _ _).comp e.continuous)
  have heq : (fun x : TateModule p M => x.val n) =
      fun x => (pr (e x)).val := by
    funext x
    exact (evaluation_restrictedEquiv positivePrime M (Fact.out : p.Prime).two_le x n).symm
  rw [heq]
  exact hc.comp Subtype.val

/-- The original inverse-limit topology makes the original additive Tate group topological. -/
instance instTopologicalAddGroup : IsTopologicalAddGroup (TateModule p M) :=
  isTopologicalAddGroup_induced
    (restrictedEquiv ⟨p, (Fact.out : p.Prime).pos⟩ M (Fact.out : p.Prime).two_le).toAddMonoidHom

/-- The existing p-adic scalar action is jointly continuous for the existing Tate topology. -/
instance instContinuousPadicSMul : ContinuousSMul ℤ_[p] (TateModule p M) := by
  constructor
  apply continuous_of_locallyConstant_coordinates p M
  intro n
  have hres : IsLocallyConstant (fun a : ℤ_[p] => (PadicInt.toZModPow n a).val) :=
    ((IsLocallyConstant.iff_continuous _).mpr (PadicInt.continuous_toZModPow n)).comp
      ZMod.val
  have happ : IsLocallyConstant (fun a : ℤ_[p] => a.appr n) := by
    have heq : (fun a : ℤ_[p] => a.appr n) =
        fun a => (PadicInt.toZModPow n a).val := by
      funext a
      exact (ZMod.val_natCast_of_lt (a.appr_lt n)).symm
    rw [heq]
    exact hres
  have hcoord := (isLocallyConstant_coordinate p M n).comp_continuous
    (continuous_snd : Continuous (Prod.snd : ℤ_[p] × TateModule p M → TateModule p M))
  have hscalar := happ.comp_continuous
    (continuous_fst : Continuous (Prod.fst : ℤ_[p] × TateModule p M → ℤ_[p]))
  exact hscalar.comp₂ hcoord (fun a x => (a : ℤ) • x)

/-- The actual coordinatewise Tate action is a continuous representation. -/
def continuousRepresentation
    (G : Type) [Monoid G] [DistribMulAction G M] :
    ContRepresentation ℤ_[p] G (TateModule p M) where
  toMonoidHom :=
    { toFun g := { rep p M G g with cont := continuous_rep M p g }
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        exact congrArg (fun f : Module.End ℤ_[p] (TateModule p M) => f x)
          (map_one (rep p M G))
      map_mul' g h := by
        apply ContinuousLinearMap.ext
        intro x
        exact congrArg (fun f : Module.End ℤ_[p] (TateModule p M) => f x)
          (map_mul (rep p M G) g h) }

/-- The actual Tate module with its existing action and topology, as a coefficient object. -/
abbrev topRep (G : Type) [Monoid G] [DistribMulAction G M] : TopRep ℤ_[p] G :=
  TopRep.of (continuousRepresentation p M G)

end TateModule
