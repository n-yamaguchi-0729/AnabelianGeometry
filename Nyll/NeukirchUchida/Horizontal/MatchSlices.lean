/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorSlices
public import Nyll.NeukirchUchida.Horizontal.SimultaneousRefinement

/-! # Conjugate slices from the correspondence of horizontal divisors -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring WithZero

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {d : ℕ}

/-- Matching every prolongation, without requiring coherent choices
between distinct places. -/
def MatchesDivisors [CharZero K] (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (d : ℕ) : Prop :=
  ∀ (U : ValuationSubring A) (v : Valuation K ℤᵐ⁰), IsHorizontalDivisor v →
    U.comap (algebraMap K A) = v.valuationSubring → Nonempty (DivisorMatch φ U d)

variable [CharZero K] [CharZero A] [Algebra.EssFiniteType ℚ K] [IsAlgClosure K A]

/-- All changes of coordinates on one divisorial family admit matches. -/
theorem MatchesDivisors.conjugate (hm : MatchesDivisors φ d)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) {U : ValuationSubring A} (hn : U ≠ ⊤)
    {x : Fin d → A} (hi : IndependentAt U x) (g : Gal(A/ℚ)) :
    IsCoatom (U.comap g.toRingEquiv.toRingHom) ∧
      Nonempty (DivisorMatch φ (U.comap g.toRingEquiv.toRingHom) d) := by
  obtain ⟨v, hv, he⟩ := (hi.conjugate g).divisor (conjugate_proper hn g) hd
  exact ⟨coatom_of_restriction (K := K) (he.symm ▸ discrete_coatom hv.1), hm _ _ hv he⟩

variable [CharZero L] [Algebra.EssFiniteType ℚ L] [IsAlgClosure L B]

/-- Common specializations of any parameter to powers of two, including
all the prescribed conjugates and all integrality tests. -/
theorem MatchesDivisors.hasConjugateSlices (hm : MatchesDivisors φ d)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) (hd' : Algebra.trdeg ℚ L = ↑(d + 1)) :
    HasConjugateSlices φ := by
  intro t ht s hs b hb T hT
  obtain ⟨U, x, hg, hu⟩ := divisor_slices K hd ht
  have hc (n) := hm.conjugate hd (hu n).1 (hu n).2.1
  let P := fun n g ↦ Classical.choice (hc n g).2
  have hgen (g : Gal(A/ℚ)) : GenericFamily atTop (fun n ↦ (P n g).W) :=
    genericFamily_matched (fun n ↦ P n g) hd' (hg.comap g.toRingEquiv.toRingHom)
      (Eventually.of_forall (fun n ↦ (hu n).2.1.conjugate g))
  have h₁ : ∀ᶠ n in atTop, s ⊆ U n := (eventually_all_finite hs).mpr fun y _ ↦ hg y
  have h₂ : ∀ᶠ n in atTop, ∀ g ∈ T, b ⊆ (P n g).W := (eventually_all_finite hT).mpr fun g _ ↦
    (eventually_all_finite hb).mpr fun y _ ↦ hgen g y
  filter_upwards [h₁, h₂] with n hn hn'
  obtain ⟨v, hv, he⟩ := (hu n).2.1.divisor (hu n).1 hd
  obtain ⟨_, _, _⟩ := hv.restriction he hd
  obtain ⟨S, hle, hS⟩ := simultaneous_refinement (U n) (P n)
    (fun g ↦ (hc n g).1) hs hn hb hT hn'
  refine ⟨S, ?_, hS⟩
  exact S.mem_nonunits_iff_or.mpr (((U n).mem_nonunits_iff_or.mp (hu n).2.2).imp_right
    (fun h hh ↦ h (hle hh)))

end Nyll.NeukirchUchida.Horizontal
