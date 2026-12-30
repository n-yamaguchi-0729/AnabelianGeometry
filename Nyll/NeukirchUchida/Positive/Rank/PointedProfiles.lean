/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueConjugation
public import Nyll.NeukirchUchida.Positive.Rank.DivisorInterpolation

/-! # Interpolation using the pointed residue isomorphisms -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}
local notation "w" u:max => (Subtype.val (divisorialEquiv k l φ u) : ValuationSubring B)

variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] {d : ℕ}
    (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ))
    (f : ∀ u : Divs k K A,
      ResidueField (divisorialEquiv k l φ u).val ≃+* ResidueField u.val)
    (hf : ∀ u : Divs k K A, RealizesResidue φ u.val (divisorialEquiv k l φ u).val (f u))

include hf hd in
/-- Above a positive-dimensional divisor the residue action fixes
the isomorphism up to a single Frobenius power. This exponent is
independent of the function being reduced. -/
theorem divisor_residue_orbit {e : B ≃+* A}
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)))
    (u : Divs k K A) {r : ResidueField (w u) ≃+* ResidueField u.val}
    (hr : ∀ b : B, ∀ ha : e b ∈ u.val, ∃ hb : b ∈ w u,
      r (residue (w u) ⟨b, hb⟩) = residue u.val ⟨e b, ha⟩) :
    (frobeniusSetoid p (ResidueField (w u)) (ResidueField u.val)).r (f u) r := by
  let X := ResidueField (u.val.comap (algebraMap K A))
  obtain ⟨a, ha, ht⟩ := u.property.residue (d := d + 1) hd
  have : Infinite X := by
    by_contra! hfin
    have hz : Algebra.trdeg k X = 0 := trdeg_eq_zero
    exact Nat.succ_ne_zero d (Nat.cast_eq_zero.mp (ht.symm.trans hz))
  apply residue_frobenius_orbit k (divisorialEquiv_decomposition k l φ u)
    (divisorialEquiv_inertia k l φ u) (hf u)
  exact pullback_residue_action he ((realization_iff_divisors k l φ e).mp he u) hr

omit [CharP L p] in
/-- Apply an arbitrary integral Frobenius shift at a single divisor. -/
theorem adjust_residue (u : Divs k K A) (i j : ℕ) :
    ∃ r : ResidueField (w u) ≃+* ResidueField u.val,
      ∀ z, f u z ^ p ^ i = r z ^ p ^ j := by
  let X := ResidueField (u.val.comap (algebraMap K A))
  let R := ResidueField u.val
  have : IsAlgClosure X R := (residue_perfection_galois K u.val p).1
  have : IsAlgClosed R := IsAlgClosure.isAlgClosed X
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP R p := residue_charP u.val
  let g := iterateFrobeniusEquiv R p i
  let h := iterateFrobeniusEquiv R p j
  exact ⟨(f u).trans (g.trans h.symm), fun z ↦ (h.apply_symm_apply (g (f u z))).symm⟩

include hf hd in
/-- Given the pointed isomorphisms in the residue dimension, only
local Frobenius exponents and separate lifts of individual functions
remain to be found. No Galois-equivariance condition is imposed on
the lifts. -/
theorem realization_iff_pointed_profiles :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∃ i j : Divs k K A → ℕ, ∀ b : B, ∃ a : A,
        ∀ u : Divs k K A, ∀ ha : a ∈ u.val, ∃ hb : b ∈ w u,
          f u (residue (w u) ⟨b, hb⟩) ^ p ^ i u = residue u.val ⟨a, ha⟩ ^ p ^ j u := by
  constructor
  · rintro ⟨e, he⟩
    choose r hr using fun u : Divs k K A ↦ pullback_residue_equiv e u.val (w u)
      ((realization_iff_divisors k l φ e).mp he u)
    have h (u : Divs k K A) : ∃ i j : ℕ, ∀ z, f u z ^ p ^ i = r u z ^ p ^ j :=
      divisor_residue_orbit k l φ p hd f hf he u (hr u)
    choose i j hij using h
    refine ⟨i, j, fun b ↦ ⟨e b, ?_⟩⟩
    intro u ha
    obtain ⟨hb, hy⟩ := hr u b ha
    exact ⟨hb, (hij u _).trans (congrArg (· ^ p ^ j u) hy)⟩
  rintro ⟨i, j, h⟩
  choose r hr using fun u ↦ adjust_residue k l φ p f u (i u) (j u)
  apply (realization_iff_residue_interpolation k l φ).mpr
  refine ⟨r, fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := h b
  refine ⟨a, fun u hu ↦ ?_⟩
  obtain ⟨hb, he⟩ := ha u hu
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP (ResidueField u.val) p := residue_charP _
  exact ⟨hb, iterateFrobenius_inj _ p (j u) ((hr u _).symm.trans he)⟩

end Nyll.NeukirchUchida.Positive
