/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PrimeCoordinates
public import Nyll.NeukirchUchida.Positive.GenericPrimes
public import Nyll.NeukirchUchida.Positive.Rank.DivisorCriterion
public import Nyll.NeukirchUchida.Positive.Rank.PoleExclusion

/-! # Matched units above all but finitely many prime divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter Divisors
open Horizontal (GenericFamily)

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))

include ih hK hL

/-- A finite list of possible independent tuples suffices for transporting
genericity. On each ultrafilter one tuple works almost everywhere. -/
theorem eventually_matched_unit {ι κ : Type*} [Finite κ] {l : Filter ι}
    {U : ι → ValuationSubring A} (hg : GenericFamily l U) (hu : ∀ i, U i ≠ ⊤)
    {t : κ → Fin d → A} (ht : ∀ i, ∃ j, IndependentAt p (U i) (t j)) (x : Bˣ) :
    ∀ᶠ i in l, ∃ P : DivisorMatch φ (U i) p d, x ∈ P.W.unitGroup := by
  choose j hj using ht
  let P (i) := Classical.choice (match_divisor φ ih hK hL ((hj i).divisor (hu i) hK))
  apply mem_iff_ultrafilter.mpr
  intro u hu'
  have hi : ∀ᶠ i in u, ∃ j, IndependentAt p (U i) (t j) :=
    Eventually.of_forall fun i ↦ ⟨j i, hj i⟩
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.mp hi
  have hW := genericFamily_matched P (hg.mono hu') ha
  exact (hW.units x).mono fun i hx ↦ ⟨P i, hx⟩

variable {ι k : Type*} [Field k] [Algebra (ZMod p) k]
    [NormalizationMonoid (MvPolynomial ι k)]
    (R : Type*) [Field R] [Algebra (MvPolynomial ι k) R]
    [IsFractionRing (MvPolynomial ι k) R] [Algebra R A] [Algebra.IsAlgebraic R A]

local notation "P" => MvPolynomial ι k

/-- The finite exceptional set can be chosen before specifying a prolongation.
It depends on the single element on the opposite side. -/
theorem cofinite_matched_units (e : Fin (d + 1) ≃ ι) (x : Bˣ) :
    ∀ᶠ q : PrimeIndex P in cofinite, ∀ U : ValuationSubring A,
      U.comap (algebraMap R A) = (place R q).valuationSubring →
      ∃ M : DivisorMatch φ U p d, x ∈ M.W.unitGroup := by
  refine eventually_all_prolongations (fun q : PrimeIndex P ↦ (place R q).valuationSubring)
    (fun U ↦ ∃ M : DivisorMatch φ U p d, x ∈ M.W.unitGroup) ?_
  intro U hu
  obtain ⟨hg, hn⟩ := generic_primes P R hu
  exact eventually_matched_unit φ ih hK hL hg hn
    (t := fun (j : Fin (d + 1)) i ↦ algebraMap R A
      (algebraMap P R (MvPolynomial.X (e (j.succAbove i)))))
    (fun q ↦ prime_coordinates (k₀ := k) R e q _ (hu q)) x

end Nyll.NeukirchUchida.Positive
