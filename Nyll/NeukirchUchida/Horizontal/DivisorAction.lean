/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorSlices
public import Nyll.NeukirchUchida.Horizontal.LevelDecomposition
public import Nyll.NeukirchUchida.Rigid.OpenConstants
public import Nyll.NeukirchUchida.Rigid.Conjugator

/-! # The action on prolonged horizontal divisors is faithful -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring WithZero Rigid

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    [Algebra.EssFiniteType ℚ K] {d : ℕ}

/-- A rational value of a parameter distinguishes it from any other
function that differs at the generic point. -/
theorem eq_one_of_fixes_divisors (hd : Algebra.trdeg ℚ K = ↑(d + 1)) (g : Gal(A/K))
    (h : ∀ (U : ValuationSubring A) (v : Valuation K ℤᵐ⁰), IsHorizontalDivisor v →
      U.comap (algebraMap K A) = v.valuationSubring → g ∈ U.decompositionSubgroup K) :
    g = 1 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have hf (t : A) (ht : Transcendental ℚ t) : g t = t := by
    obtain ⟨U, x, hu, hx⟩ := divisor_slices K hd ht
    obtain ⟨n, hn⟩ := (hu (g t - t)⁻¹).exists
    obtain ⟨hne, hi, ht'⟩ := hx n
    obtain ⟨v, hv, he⟩ := hi.divisor hne hd
    have hm := maps_nonunits (h _ _ hv he) ht'
    rw [map_sub, map_pow, map_ofNat] at hm
    have hh := (U n).nonunits.sub_mem hm ht'
    rw [sub_sub_sub_cancel_right, mem_nonunits_iff_or] at hh
    exact sub_eq_zero.mp (hh.resolve_right (not_not.mpr hn))
  ext a
  change g a = a
  by_cases ha : IsAlgebraic ℚ a
  · have hpos : Algebra.trdeg ℚ K ≠ 0 := hd.trans_ne (Nat.cast_ne_zero.mpr d.succ_ne_zero)
    obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.mp hpos).transcendental
    have ht := (transcendental_algebraMap_iff (algebraMap K A).injective).mpr hu
    have he := hf (algebraMap K A u + a) fun h ↦ ht (by
      simpa only [add_sub_cancel_right] using h.sub ha)
    rw [map_add, g.commutes] at he
    exact add_left_cancel he
  exact hf a ha

/-- An injective endomorphism preserving all open subgroups is the identity
in positive transcendence degree. -/
theorem eq_of_preserves_open (hd : Algebra.trdeg ℚ K = ↑(d + 1))
    {θ : Gal(A/K) →* Gal(A/K)} (hi : Function.Injective θ)
    (h : ∀ (H : OpenSubgroup Gal(A/K)) (g : Gal(A/K)), g ∈ H → θ g ∈ H)
    (g : Gal(A/K)) : θ g = g := by
  rw [eq_comm, ← inv_mul_eq_one]
  apply eq_one_of_fixes_divisors hd
  intro U v hv he
  obtain ⟨_, _, _⟩ := hv.restriction he hd
  have : CharZero (ResidueField U) := charZero_of_injective_algebraMap
    (algebraMap (ResidueField (U.comap (algebraMap K A))) (ResidueField U)).injective
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let i := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] A).toRingHom
  obtain ⟨τ, ht, hp, -, n, hn⟩ := exists_conjugator i Nat.prime_two
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K U)
    (open_image K i U)
  have hne : τ ≠ 1 := fun e ↦ hn fun _ _ ↦ by rw [e, AlgEquiv.one_apply]
  have hu : IsCoatom U := coatom_of_restriction (K := K) (he.symm ▸ discrete_coatom hv.1)
  exact action_on_coatom hi h hu ht hp hne g

end Nyll.NeukirchUchida.Horizontal
