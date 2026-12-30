/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Cyclotomic
public import Nyll.NeukirchUchida.Local.Powers
public import Mathlib.Algebra.CharP.Algebra

/-! # Centralizing lifts over mixed characteristic local fields -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsSepClosure K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (τ : K ≃+* K) (he : ∀ x : K, σ (algebraMap K A x) = algebraMap K A (τ x))

include hσ he in
/-- Kummer theory and separation by all powers give rigidity on a local
field of characteristic zero. No filtration condition is needed here. -/
theorem mixed_fixes_base [CharZero K] (x : K) : τ x = x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  apply (div_eq_one_iff_eq hx).mp
  apply eq_one_of_all_powers (div_ne_zero ((map_ne_zero τ).mpr hx) hx)
  intro n hn
  have : NeZero (n : A) := ⟨Nat.cast_ne_zero.mpr hn⟩
  have ha : ∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ 1 :=
    fun ζ hζ ↦ (fixes_roots σ hσ τ he hζ).trans (pow_one ζ).symm
  obtain ⟨z, hz⟩ := kummer_base σ hσ τ he ha hx
  rw [pow_one] at hz
  exact ⟨z, (eq_div_iff hx).mpr hz.symm⟩

end Nyll.NeukirchUchida.Local
