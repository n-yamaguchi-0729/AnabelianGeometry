/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorRecognition
public import Nyll.NeukirchUchida.Positive.Rank.PullbackResidue
public import Nyll.NeukirchUchida.Positive.Rank.RestrictCoatom
public import Nyll.NeukirchUchida.Positive.Rank.IntegralDivisors
public import Nyll.NeukirchUchida.Positive.PrimeDimension
public import Nyll.NeukirchUchida.Positive.ResidueInterpolation

/-! # Interpolation at divisors as a recognition criterion -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}

local notation "w" u:max => (Subtype.val (divisorialEquiv k l φ u) : ValuationSubring B)

/-- To realize the absolute group isomorphism it suffices to
interpolate individual residue profiles by functions in the first
closure. There are no equations between the functions chosen for
different elements, and regularity is tested in one direction. -/
theorem realization_iff_residue_interpolation :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∃ r : ∀ u : Divs k K A, ResidueField (w u) ≃+* ResidueField u.val,
        ∀ b : B, ∃ a : A, ∀ u : Divs k K A, ∀ ha : a ∈ u.val, ∃ hb : b ∈ w u,
          r u (residue (w u) ⟨b, hb⟩) = residue u.val ⟨a, ha⟩ := by
  constructor
  · rintro ⟨e, he⟩
    have hf := (realization_iff_divisors k l φ e).mp he
    choose r hr using fun u ↦ pullback_residue_equiv e u.val (w u) (hf u)
    exact ⟨r, fun b ↦ ⟨e b, fun u ↦ hr u b⟩⟩
  rintro ⟨r, hr⟩
  choose f hf using hr
  let R := fun u : Divs k K A ↦ (r u).toRingHom.comp (residue (w u))
  have ht (s : Set A) (hs : s.Finite) : ∃ u : Divs k K A, s ⊆ u.val := by
    obtain ⟨U, hu, h⟩ := integral_divisor_above (K := K) k s hs
    exact ⟨⟨U, hu⟩, h⟩
  obtain ⟨i, hi⟩ := ringHom_of_residue_lifts (fun u : Divs k K A ↦ u.val)
    (fun u ↦ w u) R ht f hf
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  have hsur := surjective_equal_dimension k l hd (trdeg_nat_of_iso k l φ hd) i
  let e := RingEquiv.ofBijective i ⟨i.injective, hsur⟩
  refine ⟨e, (realization_iff_divisors k l φ e).mpr ?_⟩
  intro u
  have hle : u.val.comap e.toRingHom ≤ w u := by
    intro b hb
    exact (hf b u (by rw [← hi]; exact hb)).choose
  exact (comap_eq_of_integral u.property.coatom e.toRingHom
    (divisorialEquiv k l φ u).property.coatom.1 hle).symm

end Nyll.NeukirchUchida.Positive
