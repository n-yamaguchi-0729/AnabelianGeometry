/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Descent of p-adic linear forms from bounds on finite reductions -/

@[expose] public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]
variable {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]

/-- A p-adic linear functional descends a surjection when its reductions have
bounded p-power order on the kernel, uniformly in the reduction level. -/
theorem existsUnique_linearFactor_of_uniform_torsion
    (sp : M →ₗ[ℤ_[p]] N) (hsurj : Function.Surjective sp) (f : M →ₗ[ℤ_[p]] ℤ_[p])
    (e : ℕ) (h : ∀ x ∈ LinearMap.ker sp, ∀ n : ℕ,
      (p ^ e) • PadicInt.toZModPow n (f x) = 0) :
    ∃! g : N →ₗ[ℤ_[p]] ℤ_[p], g.comp sp = f := by
  have hker : LinearMap.ker sp ≤ LinearMap.ker f := by
    intro x hx
    have hz : (p ^ e) • f x = 0 := PadicInt.ext_of_toZModPow.mp fun n ↦ by
      rw [map_nsmul, map_zero]
      exact h x hx n
    have hp : ((p : ℤ_[p]) ^ e) ≠ 0 :=
      pow_ne_zero e (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp (by
      simpa only [nsmul_eq_mul, Nat.cast_pow] using hz)).resolve_left hp)
  let g := sp.liftOfSurjective hsurj ⟨f, hker⟩
  have hg : g.comp sp = f := LinearMap.ext fun x ↦ sp.equivOfSurjective_apply hsurj hker
  refine ⟨g, hg, fun g' hg' ↦ LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact LinearMap.congr_fun (hg'.trans hg.symm) x

end PadicInt
