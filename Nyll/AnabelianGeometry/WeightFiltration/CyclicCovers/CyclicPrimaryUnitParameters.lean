module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.PrimaryRootsPadicParameter

/-! # Compatible representatives of the primary inertia parameters -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.InverseSystems EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

/-- Multiplication by a p-adic unit acts on the additive parameter
viewed as a multiplicative group. -/
def padicUnitParameterMulEquiv (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    Multiplicative ℤ_[p] ≃* Multiplicative ℤ_[p] where
  toFun z := Multiplicative.ofAdd ((u : ℤ_[p]) * z.toAdd)
  invFun z := Multiplicative.ofAdd (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z.toAdd)
  left_inv z := by
    change Multiplicative.ofAdd (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) * z.toAdd)) = z
    rw [← mul_assoc, Units.inv_mul, one_mul]
    rfl
  right_inv z := by
    change Multiplicative.ofAdd ((u : ℤ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z.toAdd)) = z
    rw [← mul_assoc, Units.mul_inv, one_mul]
    rfl
  map_mul' a b := congrArg Multiplicative.ofAdd (mul_add (u : ℤ_[p]) a.toAdd b.toAdd)

/-- The inverse limit of the prime-to-characteristic roots of unity. -/
abbrev CyclicPrimaryRoots (κ : Type) [Field κ] : Type :=
  (primeToRootsSystem κ κ).inverseLimit

/-- The maximal pro-p quotient of the prime-to-characteristic roots inverse limit. -/
abbrev CyclicPrimaryRootsQuotient (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] : Type :=
  CyclicPrimaryRoots κ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) (CyclicPrimaryRoots κ)

variable (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime]

/-- The same recovered unit acts as an automorphism of the original
primary quotient of the roots system. -/
def primaryRootsPadicUnitMulEquiv
    (e : Multiplicative ℤ_[p] ≃ₜ* CyclicPrimaryRootsQuotient κ p) (u : ℤ_[p]ˣ) :
    CyclicPrimaryRootsQuotient κ p ≃* CyclicPrimaryRootsQuotient κ p :=
  e.symm.toMulEquiv.trans ((padicUnitParameterMulEquiv p u).trans e.toMulEquiv)

theorem primaryRootsPadicUnitMulEquiv_apply
    (e : Multiplicative ℤ_[p] ≃ₜ* CyclicPrimaryRootsQuotient κ p) (u : ℤ_[p]ˣ) (z : ℤ_[p]) :
    primaryRootsPadicUnitMulEquiv κ p e u (e (Multiplicative.ofAdd z)) =
      e (Multiplicative.ofAdd ((u : ℤ_[p]) * z)) := by
  change e (padicUnitParameterMulEquiv p u (e.symm (e (Multiplicative.ofAdd z)))) = _
  rw [e.symm_apply_apply]
  rfl

/-- The two original roots parameters can be chosen above the two matched
values in the primary quotient, with the recovered unit acting exactly. -/
theorem exists_primaryRoots_parameter_pair
    (e : Multiplicative ℤ_[p] ≃ₜ* CyclicPrimaryRootsQuotient κ p) (u : ℤ_[p]ˣ) (z : ℤ_[p]) :
    let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) (CyclicPrimaryRoots κ))
    ∃ b₁ b₂ : CyclicPrimaryRoots κ, q b₁ = e (Multiplicative.ofAdd z) ∧
      q b₂ = e (Multiplicative.ofAdd ((u : ℤ_[p]) * z)) ∧
      primaryRootsPadicUnitMulEquiv κ p e u (q b₁) = q b₂ := by
  intro q
  obtain ⟨b₁, hb₁⟩ := QuotientGroup.mk'_surjective
    (proCResidualCore (FiniteGroupClass.pGroup p) (CyclicPrimaryRoots κ))
    (e (Multiplicative.ofAdd z))
  obtain ⟨b₂, hb₂⟩ := QuotientGroup.mk'_surjective
    (proCResidualCore (FiniteGroupClass.pGroup p) (CyclicPrimaryRoots κ))
    (e (Multiplicative.ofAdd ((u : ℤ_[p]) * z)))
  exact ⟨b₁, b₂, hb₁, hb₂, (congrArg (primaryRootsPadicUnitMulEquiv κ p e u) hb₁).trans
    ((primaryRootsPadicUnitMulEquiv_apply κ p e u z).trans hb₂.symm)⟩

end AnabelianGeometry.WeightFiltration
