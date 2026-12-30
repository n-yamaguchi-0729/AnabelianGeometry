/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleCohomology.Frobenius.ScalarPowerRanges

/-! # Eigenvectors separated from every positive power of a scalar -/

public section

universe u v

open Function Module

namespace LinearMap

variable {K : Type u} [Field K] {V W : Type v} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {q r : K}

/-- An eigenvector with scalar distinct from every root-of-unity
multiple of the given scalar belongs to the scalar power core. -/
theorem eigenvector_mem_scalarPowerCore (T : Module.End K V)
    (hr : ∀ n : ℕ, 0 < n → r ^ n ≠ q ^ n) {x : V} (he : T x = r • x) :
    x ∈ scalarPowerCore T q := by
  have hpow (m : ℕ) : (T ^ m) x = r ^ m • x := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_smul]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  rw [scalarPowerCore, Submodule.mem_iInf]
  intro n
  refine ⟨(r ^ (n : ℕ) - q ^ (n : ℕ))⁻¹ • x, ?_⟩
  rw [map_smul]
  change (r ^ (n : ℕ) - q ^ (n : ℕ))⁻¹ • ((T ^ (n : ℕ)) x - q ^ (n : ℕ) • x) = x
  rw [hpow, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr (hr n n.pos))]

/-- Eigenvalues separated from the scalar pass through an equivariant
embedding whose image is exactly the scalar power core. -/
theorem exists_eigenvector_of_scalarPowerCore
    (T : Module.End K V) (B : Module.End K W) (j : W →ₗ[K] V)
    (hj : Injective j) (hT : ∀ y, T (j y) = j (B y))
    (hcore : j.range = scalarPowerCore T q)
    (hr : ∀ n : ℕ, 0 < n → r ^ n ≠ q ^ n) {x : V} (hx : x ≠ 0) (he : T x = r • x) :
    ∃ y : W, y ≠ 0 ∧ B y = r • y ∧ j y = x := by
  have hm := eigenvector_mem_scalarPowerCore T hr he
  rw [← hcore] at hm
  obtain ⟨y, rfl⟩ := hm
  exact ⟨y, fun hy ↦ hx (hy ▸ map_zero j),
    hj ((hT y).symm.trans (he.trans (map_smul j r y).symm)), rfl⟩

end LinearMap
