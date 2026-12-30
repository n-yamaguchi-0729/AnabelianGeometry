/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.GaloisCohomology.Kummer.Concrete.ArithmeticProPKummerCocycles
public import Nyll.EtaleFundamentalGroups.Cohomology.SemilinearTorsorDescent

/-!
# The original finite Kummer fibers as actions of the retained arithmetic quotient

The same finite torsor, root action and arithmetic representatives are retained. The
geometric residual and derived kernels act trivially by the proved descent of their actual
displacement cocycles. Consequently these fibers can be transported by a marked metabelian
isomorphism without any full π₁ lift.
-/

@[expose] public section
noncomputable section

open EtaleFundamentalGroups.Cohomology

namespace ProCGroups.ProC

open Abelian.MixedAbelianProSigma

universe u v w z

variable (p : ℕ) [Fact p.Prime]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {C : Type w} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    [MulDistribMulAction Γ C]
    {T : Type z} [Torsor C T] [MulAction P T]
    [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul P T]

/-- The original finite Kummer fiber carries a continuous action of the actual
arithmetic metabelian quotient; no kernel-triviality assumption is added. -/
theorem exists_arithmeticProPMetabelian_torsor_action
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (n : ℕ) (hpow : ∀ c : C, c ^ (p ^ n) = 1)
    (hsemi : ∀ (x : P) (c : C) (t : T), x • (c • t) = (π x • c) • (x • t)) :
    let B := ArithmeticProPMetabelianQuotient p π
    let F : P →ₜ* B :=
      (arithmeticMetabelianMk (arithmeticProPProjection p π).toMonoidHom.ker).comp
        (arithmeticProPMk p π.toMonoidHom.ker)
    ∃ act : MulAction B T,
      (∀ (x : P) (t : T), act.toSMul.smul (F x) t = x • t) ∧
      (let := act; ContinuousSMul B T) ∧
      (let := act; ∀ (b : B) (c : C) (t : T),
        b • (c • t) = (arithmeticProPMetabelianProjection p π b • c) • (b • t)) := by
  intro B F
  have hF : Function.Surjective F :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hkernel (x : P) (hx : F x = 1) (t : T) : x • t = t := by
    let f : C(P, C) := ⟨fun y => semilinearDisplacement t y,
      (continuous_of_discreteTopology : Continuous (fun y : T => (y /ₛ t : C))).comp
        (continuous_id.smul continuous_const)⟩
    have hf (a b : P) : f (a * b) = (π a • f b) * f a :=
      semilinearDisplacement_mul π.toMonoidHom hsemi t a b
    obtain ⟨g, hg, _⟩ := exists_arithmeticProPMetabelian_cocycle p π n hpow f hf
    have hxt : (x • t) /ₛ t = (1 : C) := by
      calc
        (x • t) /ₛ t = g (F x) := (hg x).symm
        _ = g (F 1) := congrArg g (hx.trans F.map_one.symm)
        _ = (1 : P) • t /ₛ t := hg 1
        _ = 1 := by rw [one_smul, sdiv_self]
    exact sdiv_eq_one_iff_eq.mp hxt
  let act : MulAction B T := descendedTorsorAction F.toMonoidHom hF hkernel
  have hmk (x : P) (t : T) : act.toSMul.smul (F x) t = x • t :=
    torsorAction_eq_of_quotient_eq F.toMonoidHom hkernel _ x
      (hF (F x)).choose_spec t
  refine ⟨act, hmk, ?_, ?_⟩
  · let := act
    change ContinuousSMul B T
    have hquot : Topology.IsQuotientMap F :=
      (QuotientGroup.isQuotientMap_mk _).comp (QuotientGroup.isQuotientMap_mk _)
    refine ⟨continuous_prod_of_discrete_right.mpr ?_⟩
    intro t
    apply hquot.continuous_iff.mpr
    have heq : (fun b : B => b • t) ∘ F = fun x : P => x • t := by
      funext x
      exact hmk x t
    rw [heq]
    exact continuous_id.smul continuous_const
  · change ∀ (b : B) (c : C) (t : T),
      act.toSMul.smul b (c • t) =
        (arithmeticProPMetabelianProjection p π b • c) • act.toSMul.smul b t
    intro b c t
    obtain ⟨x, rfl⟩ := hF b
    exact (hmk x (c • t)).trans ((hsemi x c t).trans
      (congrArg (fun y : T => (π x • c) • y) (hmk x t).symm))

end ProCGroups.ProC
