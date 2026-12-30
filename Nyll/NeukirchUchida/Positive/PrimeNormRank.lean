/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.Cancellation
public import Nyll.NeukirchUchida.Positive.PrimeNormOrder
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Finite rank of norm systems over a finite constant field -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal KummerMap Divisors Filter

/-- Over a finite field the polynomial ring has only finitely many units. -/
theorem finite_polynomial_units (ι k : Type*) [Field k] [Finite k] :
    Finite (MvPolynomial ι k)ˣ := by
  refine Finite.of_injective
    (fun x : (MvPolynomial ι k)ˣ ↦ MvPolynomial.constantCoeff (x : MvPolynomial ι k)) ?_
  intro x y h
  obtain ⟨r, _, hx⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp x.isUnit
  obtain ⟨s, _, hy⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp y.isUnit
  change MvPolynomial.constantCoeff (x : MvPolynomial ι k) =
    MvPolynomial.constantCoeff (y : MvPolynomial ι k) at h
  rw [hx, hy, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C] at h
  exact Units.ext (hx.trans ((congrArg MvPolynomial.C h).trans hy.symm))

variable (P R : Type*) [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P]
    [NormalizationMonoid P] [Finite Pˣ] [Field R] [Algebra P R] [IsFractionRing P R]

/-- Functions which have order zero on a cofinite set of primes lie in a single
finitely generated multiplicative group. The kernel of the remaining orders
consists of global units. -/
theorem fg_of_cofinite_primes (s : Set (PrimeIndex P)) (hs : sᶜ.Finite) :
    (orders (place R '' s)).ker.FG := by
  let t := place R '' sᶜ
  have : Finite t := hs.image (place R)
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (orders t) (IsNoetherian.noetherian _) ?_
  let M := (orders (place R '' s)).ker ⊓ (orders t).ker
  have hfin : (M : Set (Additive Rˣ)).Finite := by
    let f (u : Pˣ) := Additive.ofMul (Units.map (algebraMap P R).toMonoidHom u)
    refine (Set.finite_range f).subset ?_
    intro x hx
    have h₁ := orders_eq_zero.mp ((LinearMap.mem_ker.mp hx.1) :
      orders (place R '' s) x = 0)
    have h₂ := orders_eq_zero.mp ((LinearMap.mem_ker.mp hx.2) : orders t x = 0)
    obtain ⟨u, hu⟩ := unit_of_places (R := P) x.toMul.ne_zero (fun q ↦ by
      by_cases hq : q ∈ s
      · exact h₁ _ ⟨q, hq, rfl⟩
      exact h₂ _ ⟨q, hq, rfl⟩)
    have he : Units.map (algebraMap P R).toMonoidHom u = x.toMul := Units.ext hu
    exact ⟨u, congrArg Additive.ofMul he⟩
  simpa only [Submodule.span_eq] using Submodule.fg_span (R := ℤ) hfin

variable {K : Type*} [Field K] [Algebra R K] [FiniteDimensional R K]
    {p : ℕ} [Fact p.Prime] [CharP R p]

/-- A coherent system of prime-to-characteristic classes unramified above
almost all prime polynomials has norm representatives in one finitely
generated group, independent of the exponent. -/
theorem finiteRank_norm_of_primes (a : ∀ n : ℕ, p.Coprime n → Classes n K)
    (ha : ∀ m n hm hn (d : m ∣ n), reduce d (a n hn) = a m hm)
    (h : ∀ᶠ q : PrimeIndex P in cofinite, ∀ V : ValuationSubring K,
      V.comap (algebraMap R K) = (place R q).valuationSubring →
      ∀ n hn, a n hn ∈ unitClasses V n) :
    ∃ M : Submodule ℤ (Additive Rˣ), M.FG ∧
      ∀ n hn, ∃ y : M, classNorm R n (a n hn) = classOf n y.val.toMul := by
  let s := {q : PrimeIndex P | ∀ V : ValuationSubring K,
    V.comap (algebraMap R K) = (place R q).valuationSubring →
    ∀ n hn, a n hn ∈ unitClasses V n}
  have hs : sᶜ.Finite := eventually_cofinite.mp h
  refine ⟨_, fg_of_cofinite_primes P R s hs, fun n hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := classOf_surjective n (classNorm R n (a n hn))
  obtain ⟨y, hy, he⟩ := cancel_orders P n x
  refine ⟨⟨Additive.ofMul y, LinearMap.mem_ker.mpr (orders_eq_zero.mpr ?_)⟩,
    hx.symm.trans hy.symm⟩
  rintro _ ⟨q, hq, rfl⟩
  exact he q (primeTo_norm_order a ha hq n hn x hx.symm)

end Nyll.NeukirchUchida.Positive
