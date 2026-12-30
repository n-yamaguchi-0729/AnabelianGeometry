/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitScale
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation

/-! # The local centralizer fixes all roots of unity -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory WithZero KummerAction

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsSepClosure K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (τ : K ≃+* K) (he : ∀ x : K, σ (algebraMap K A x) = algebraMap K A (τ x))

include hσ he in
/-- Evaluating the Kummer class on a uniformizer recovers the exponent
modulo every modulus prime to the field characteristic. -/
theorem fixes_roots {n : ℕ} [NeZero (n : A)] {ζ : A} (hζ : ζ ^ n = 1) : σ ζ = ζ := by
  have : IsSepClosed A := IsSepClosure.sep_closed K
  have : NeZero n := .of_neZero_natCast A
  let v := localIntegerValuation K
  obtain ⟨t, ht⟩ := localIntegerValuation_surjective K (exp (-1))
  change v t = exp (-1) at ht
  have ht₀ := v.ne_zero_iff.mp (ht.trans_ne exp_ne_zero)
  have h : log (v (τ t)) = -1 := map_uniformizer v (v.comap τ.toRingHom)
    ((localIntegerValuation_surjective K).comp τ.surjective) (fun _ hx ↦ map_unit σ hσ τ he v hx) ht
  obtain ⟨a, -, ha⟩ := cyclotomic_exponent σ n
  obtain ⟨z, hz⟩ := kummer_base σ hσ τ he ha ht₀
  have hz₀ : z ≠ 0 := fun e ↦ (map_ne_zero τ).mpr ht₀ (by
    rw [hz, e, zero_pow (NeZero.ne n), zero_mul])
  rw [hz, map_mul, map_pow, map_pow,
    log_mul (pow_ne_zero _ (v.ne_zero_iff.mpr hz₀)) (pow_ne_zero _ (v.ne_zero_iff.mpr ht₀)),
    log_pow, log_pow, ht, log_exp, nsmul_eq_mul, nsmul_eq_mul] at h
  have hexp : (a : ℤ) - 1 = n * log (v z) := by omega
  have hζ₀ : ζ ≠ 0 := fun e ↦ zero_ne_one (α := A) (by
    rw [e, zero_pow (NeZero.ne n)] at hζ; exact hζ)
  have hpow : ζ ^ ((a : ℤ) - 1) = 1 := by
    rw [hexp, zpow_mul, zpow_natCast, hζ, one_zpow]
  rw [zpow_sub₀ hζ₀, zpow_natCast, zpow_one, div_eq_one_iff_eq hζ₀] at hpow
  exact (ha ζ hζ).trans hpow

end Nyll.NeukirchUchida.Local
