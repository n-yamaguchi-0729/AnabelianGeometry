/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Perfection
public import Nyll.NeukirchUchida.KummerAction

/-! # Kummer comparison in the presence of inseparability -/

public section

namespace Nyll.NeukirchUchida.Positive

open KummerAction

variable {K A : Type*} [Field K] [Field A] {p n a : ℕ} [Fact p.Prime]

/-- A modulus prime to the characteristic stays nonzero in the closure. -/
theorem neZero_cast (A : Type*) [Field A] [CharP A p] (hn : p.Coprime n) :
    NeZero (n : A) :=
  ⟨mt (CharP.cast_eq_zero_iff A p n).mp ((Fact.out (p := p.Prime)).coprime_iff_not_dvd.mp hn)⟩

variable [Algebra K A] [IsAlgClosure K A] [CharP K p]

/-- When both the input and its image lie in the base field, their
Kummer classes differ by the exponent on the roots of unity. The base
itself need not be invariant under the automorphism. -/
theorem kummer_comparison (σ : A ≃+* A)
    (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (hn : p.Coprime n) (ha : ∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ a)
    {x y : K} (hx : x ≠ 0) (he : σ (algebraMap K A x) = algebraMap K A y) :
    ∃ z : K, y = z ^ n * x ^ a := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have := neZero_cast A hn
  obtain ⟨u, hf, hu⟩ := kummer_fixed_witness σ hσ ha hx
  rw [he, ← map_pow, ← map_div₀] at hu
  obtain ⟨z, hz⟩ := power_of_fixed hn hf hu
  exact ⟨z, ((eq_div_iff (pow_ne_zero _ hx)).mp hz).symm⟩

end Nyll.NeukirchUchida.Positive
