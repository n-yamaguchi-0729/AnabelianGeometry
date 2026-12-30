/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PrimePowerMultiplicationMonodromy
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma

/-! # The residual core detected by native prime-power monodromy -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups ProCGroups.ProC

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

universe u

variable {K : Type u} [Field K] [CharZero K] [IsSepClosed K]
  {A : Scheme.{u}} {f : A ⟶ Spec (.of K)} [IsProper f] [Smooth f]
  [GeometricallyConnected f]
  (G : RelativeGroupLaw K f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

/-- Native prime-power Tate monodromy is faithful on the actual maximal
pro-p quotient of the geometric abelian scheme fundamental group. -/
theorem toPrimePowerTateHom_ker_eq_residualCore :
    (toPrimePowerTateHom p G hc).toMonoidHom.ker =
      proCResidualCore (FiniteGroupClass.pGroup p) π₁ᵉᵗ((G.one (𝟙 (Spec (.of K)))).val) := by
  let P := toPrimePowerTateHom p G hc
  let m₀ : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let S := sigmaTorsionIndices ({p} : Set ℕ)
  let hS := sigmaTorsionIndices_singleton_prime p
  let hI (n : S) : IsUnit ((n.val : ℕ) : K) := unitIndex_charZero n.val
  let Q := toSigmaTateHom G hc ({p} : Set ℕ) hI
  rw [← FiniteGroupClass.sigmaGroup_singleton_eq_pGroup p,
    ← toSigmaTateHom_ker_eq_residualCore G hc ({p} : Set ℕ) hI]
  change P.toMonoidHom.ker = Q.toMonoidHom.ker
  ext g
  change P g = 1 ↔ Q g = 1
  constructor
  · intro hg
    apply Multiplicative.toAdd.injective
    apply RestrictedTateModule.ext
    intro n
    have hn : n.val ∈ Submonoid.powers m₀ := hS.le n.property
    obtain ⟨m, hm⟩ := hn
    have hIndex : (⟨m₀ ^ m, unitIndex_charZero _⟩ : unitIndices K) = ⟨n.val, hI n⟩ :=
      Subtype.ext hm
    have heval := toPrimePowerTateHom_proj p G hc g m
    change TateModule.proj p (G.AlgPoints hc K) m (P g).toAdd =
      (monodromy G hc ⟨m₀ ^ m, unitIndex_charZero _⟩ g).val at heval
    rw [hg] at heval
    change (monodromy G hc ⟨n.val, hI n⟩ g).val = 0
    exact (congrArg (fun j : unitIndices K => (monodromy G hc j g).val) hIndex).symm.trans
      heval.symm
  · intro hg
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext m
    let n : S := ⟨m₀ ^ m, hS.ge ⟨m, rfl⟩⟩
    have heval := congrArg (fun z : Multiplicative (RestrictedTateModule (G.AlgPoints hc K) S) =>
      RestrictedTateModule.evaluation (G.AlgPoints hc K) S n z.toAdd) hg
    change TateModule.proj p (G.AlgPoints hc K) m (P g).toAdd = 0
    exact (toPrimePowerTateHom_proj p G hc g m).trans heval

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
