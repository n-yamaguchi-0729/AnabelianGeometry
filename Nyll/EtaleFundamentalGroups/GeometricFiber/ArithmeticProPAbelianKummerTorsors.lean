/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.EtaleFundamentalGroups.Cohomology.ArithmeticProPKummerTorsors

/-!
# Actual finite Kummer fibers on the first geometric p-primary quotient

The geometric action is a character into the finite roots group. This kills
the entire closed commutator, giving a stronger descent than metabelian
descent while retaining the original representatives and arithmetic action.
-/

@[expose] public section

noncomputable section

open EtaleFundamentalGroups.Cohomology

namespace ProCGroups.ProC

open Abelian Abelian.MixedAbelianProSigma

universe u v w z

variable (p : ℕ) [Fact p.Prime]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    {C : Type w} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C] [Finite C]
    [MulDistribMulAction Γ C]

/-- Every finite p-primary Kummer cocycle descends to the actual first
geometric pro-p quotient with the original values and coefficients. -/
theorem exists_arithmeticProPAbelian_cocycle
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (n : ℕ) (hpow : ∀ c : C, c ^ p ^ n = 1)
    (f : C(P, C)) (hf : ∀ x y, f (x * y) = (π x • f y) * f x) :
    let q := arithmeticProPProjection p π
    let B := ArithmeticFirstQuotient q.toMonoidHom.ker
    let F : P →ₜ* B := (arithmeticFirstMk q.toMonoidHom.ker).comp
      (arithmeticProPMk p π.toMonoidHom.ker)
    ∃ g : C(B, C), (∀ x, g (F x) = f x) ∧
      ∀ x y, g (x * y) = (arithmeticFirstProjection q x • g y) * g x := by
  intro q B F
  obtain ⟨g, hgf, hg⟩ := exists_arithmeticProP_cocycle p π n hpow f hf
  let χ := geometricCocycleCharacter q g hg
  let N := arithmeticFirstKernel q.toMonoidHom.ker
  have hN : N ≤ q.toMonoidHom.ker := by
    rintro x ⟨d, _, rfl⟩
    exact d.property
  have hkill (x) (hx : x ∈ N) : g x = 1 := by
    obtain ⟨d, hd, rfl⟩ := hx
    have hmk : TopologicalAbelianization.mk _ d = 1 :=
      (QuotientGroup.eq_one_iff d).mpr hd
    calc
      g d.val = TopologicalAbelianization.lift χ (TopologicalAbelianization.mk _ d) :=
        (TopologicalAbelianization.lift_apply_mk χ d).symm
      _ = 1 := by rw [hmk, map_one]
  obtain ⟨a, ha, hcross⟩ := exists_continuous_cocycle_quotient q N hN g hg hkill
  exact ⟨a, fun x => (ha _).trans (hgf x), hcross⟩

variable {T : Type z} [Torsor C T] [MulAction P T]
    [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul P T]

/-- The original named Kummer fiber is an actual continuous action of the
geometrically pro-p abelian arithmetic quotient. -/
theorem exists_arithmeticProPAbelian_torsor_action
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (n : ℕ) (hpow : ∀ c : C, c ^ p ^ n = 1)
    (hsemi : ∀ (x : P) (c : C) (t : T), x • (c • t) = (π x • c) • (x • t)) :
    let q := arithmeticProPProjection p π
    let B := ArithmeticFirstQuotient q.toMonoidHom.ker
    let F : P →ₜ* B := (arithmeticFirstMk q.toMonoidHom.ker).comp
      (arithmeticProPMk p π.toMonoidHom.ker)
    ∃ act : MulAction B T,
      (∀ (x : P) (t : T), act.toSMul.smul (F x) t = x • t) ∧
      (let := act; ContinuousSMul B T) ∧
      (let := act; ∀ (b : B) (c : C) (t : T),
        b • (c • t) = (arithmeticFirstProjection q b • c) • (b • t)) := by
  intro q B F
  have hF : Function.Surjective F :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hkernel (x : P) (hx : F x = 1) (t : T) : x • t = t := by
    let f : C(P, C) := ⟨fun y => semilinearDisplacement t y,
      (continuous_of_discreteTopology : Continuous (fun y : T => (y /ₛ t : C))).comp
        (continuous_id.smul continuous_const)⟩
    have hf (a b : P) : f (a * b) = (π a • f b) * f a :=
      semilinearDisplacement_mul π.toMonoidHom hsemi t a b
    obtain ⟨g, hg, _⟩ := exists_arithmeticProPAbelian_cocycle p π n hpow f hf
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
        (arithmeticFirstProjection q b • c) • act.toSMul.smul b t
    intro b c t
    obtain ⟨x, rfl⟩ := hF b
    exact (hmk x (c • t)).trans ((hsemi x c t).trans
      (congrArg (fun y : T => (π x • c) • y) (hmk x t).symm))

end ProCGroups.ProC
