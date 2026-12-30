/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Nyll.ValuedFieldTheory.LocalField.Analytic.FiniteOrderAutomorphism

/-!
# Finiteness detected by an integral representation

An odd-prime reduction separates a family of integral matrices when distinct
matrices have nontrivial finite-order quotients. The family need not come
with a group law.
-/

public section

noncomputable section

namespace AbFaithfulness

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
  [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]

private theorem separated_finite_free_padic
    (x : M) (h : ∀ n : ℕ, 0 < n → ∃ y : M, (p : ℤ_[p]) ^ n • y = x) : x = 0 := by
  let e := (Module.finBasis ℤ_[p] M).equivFun
  apply e.injective
  rw [map_zero]
  funext i
  change e x i = 0
  by_contra hx
  obtain ⟨y, hy⟩ := h ((e x i).valuation + 1) (Nat.succ_pos _)
  have he := congrArg (fun z => e z i) hy
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at he
  have hn : e y i ≠ 0 := fun hz => hx (he.symm.trans (by rw [hz, mul_zero]))
  have hv := PadicInt.valuation_p_pow_mul ((e x i).valuation + 1) (e y i) hn
  rw [he] at hv
  omega

private theorem finite_order_end_eq_one_of_sub_eq_smul
    (hp : p ≠ 2) (T : Module.End ℤ_[p] M) (hT : IsOfFinOrder T)
    (hdiv : ∀ x : M, ∃ y : M, T x - x = (p : ℤ_[p]) • y) : T = 1 := by
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ_[p] M
  have hu : IsOfFinOrder hT.unit := Units.isOfFinOrder_val.mp hT
  have he : e hT.unit = 1 := eq_one_of_isOfFinOrder_of_trivial_mod_prime hp
    separated_finite_free_padic (e hT.unit) (e.toMonoidHom.isOfFinOrder hu) hdiv
  exact congrArg LinearEquiv.toLinearMap he

/-- A family of linear endomorphisms of a finite free adic lattice is
finite if every pairwise quotient has finite order and detects equality. -/
theorem finite_of_isOfFinOrder_end_quotients
    {ι : Type*} (hp : p ≠ 2) (ρ σ : ι → Module.End ℤ_[p] M)
    (hr : ∀ i, ρ i * σ i = 1) (hf : ∀ i j, IsOfFinOrder (ρ i * σ j))
    (hd : ∀ i j, ρ i * σ j = 1 → i = j) : Finite ι := by
  let E := Module.End ℤ_[p] M
  let n := Module.finrank ℤ_[p] E
  let b : E ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p]) := (Module.finBasis ℤ_[p] E).equivFun
  let red (i : ι) (r : Fin n) := PadicInt.toZMod (b (ρ i) r)
  apply Finite.of_injective red
  intro i j he
  have hdiv (r : Fin n) : (p : ℤ_[p]) ∣ b (ρ i - ρ j) r := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun he r
  choose c hc using hdiv
  have heq : ρ i - ρ j = (p : ℤ_[p]) • b.symm c := by
    apply b.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact funext hc
  apply hd
  apply finite_order_end_eq_one_of_sub_eq_smul hp _ (hf i j)
  intro x
  refine ⟨(b.symm c) (σ j x), ?_⟩
  have hx : ρ j (σ j x) = x := LinearMap.congr_fun (hr j) x
  have hz := LinearMap.congr_fun heq (σ j x)
  rw [LinearMap.sub_apply, hx] at hz
  exact hz

end AbFaithfulness
