/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueTranslate
public import Nyll.NeukirchUchida.Positive.Rank.DivisorFrobenius
public import Nyll.NeukirchUchida.Positive.Rank.PointedProfiles

/-! # Frobenius orbits of separate lifts of residue values -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Pointwise Horizontal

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

include hd hf in
/-- Pointed residue isomorphisms at translated divisors intertwine
the transport of residues up to a Frobenius shift. -/
theorem residue_translate_related (u v : Divs k K A) (g : Gal(A/K))
    (hv : v.val = g⁻¹ • u.val) :
    ∃ e : ResidueField v.val ≃+* ResidueField u.val,
      (∀ a : A, ∀ hy : g a ∈ u.val, ∃ hx : a ∈ v.val,
        e (residue v.val ⟨a, hx⟩) = residue u.val ⟨g a, hy⟩) ∧
      ∀ b : B, ∀ hy : φ g b ∈ w u, ∃ hx : b ∈ w v,
        Related p (f u (residue (w u) ⟨φ g b, hy⟩)) (e (f v (residue (w v) ⟨b, hx⟩))) := by
  have hz : w v = (φ g)⁻¹ • w u := by
    rw [← map_inv]
    exact divisorialEquiv_smul k l φ u v g⁻¹ hv
  obtain ⟨e, r, he, hr, ha⟩ := residue_translate_pair φ g u.val v.val (w u) (w v) hv hz (hf v)
  let X := ResidueField (u.val.comap (algebraMap K A))
  obtain ⟨a, hX, ht⟩ := u.property.residue (d := d + 1) hd
  have : Infinite X := by
    by_contra! hfin
    have h : Algebra.trdeg k X = 0 := trdeg_eq_zero
    exact Nat.succ_ne_zero d (Nat.cast_eq_zero.mp (ht.symm.trans h))
  obtain ⟨i, j, h⟩ := residue_frobenius_orbit (p := p) k (divisorialEquiv_decomposition k l φ u)
    (divisorialEquiv_inertia k l φ u) (hf u) ha
  refine ⟨e, he, fun b hb ↦ ?_⟩
  obtain ⟨hb', he'⟩ := hr b hb
  exact ⟨hb', i, j, by rw [he']; exact h _⟩

include hd hf in
/-- If a function realizes a residue profile up to independent
Frobenius powers, the stabilizer of the profile acts on the function
through its Frobenius orbit. No coherence of the powers is used. -/
theorem related_of_fixed_profile (b : B) (a : A)
    (hint : ∀ u : Divs k K A, a ∈ u.val ↔ b ∈ w u)
    (h : ∀ u : Divs k K A, ∀ ha : a ∈ u.val, ∀ hb : b ∈ w u,
      Related p (f u (residue (w u) ⟨b, hb⟩)) (residue u.val ⟨a, ha⟩))
    (g : Gal(A/K)) (hg : φ g b = b) :
    Related p a (g a) := by
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hd' : 1 < Algebra.trdeg k K := by
    rw [hd, ← Nat.cast_one (R := Cardinal)]
    exact Nat.cast_lt.mpr (by omega)
  apply (frobenius_iff_divisors k p hd' a (g a)).mpr
  intro U hu ha
  let u : Divs k K A := ⟨U, hu⟩
  let v : Divs k K A := ⟨g⁻¹ • U, by rw [Horizontal.restrict_smul]; exact hu⟩
  obtain ⟨e, he, hr⟩ := residue_translate_related k l φ p hd f hf u v g rfl
  have hb := (hint u).mp ha
  have hb' : φ g b ∈ w u := by rw [hg]; exact hb
  obtain ⟨hv, htr⟩ := hr b hb'
  have hga : g a ∈ U := ValuationSubring.mem_inv_pointwise_smul_iff.mp ((hint v).mpr hv)
  obtain ⟨ha', he'⟩ := he a hga
  have hb'' : (⟨φ g b, hb'⟩ : w u) = ⟨b, hb⟩ := Subtype.ext hg
  rw [hb''] at htr
  refine ⟨hga, ((h u ha hb).symm.trans htr).trans ?_⟩
  obtain ⟨i, j, h'⟩ := h v ha' hv
  refine ⟨i, j, ?_⟩
  change _ = residue u.val ⟨g a, hga⟩ ^ p ^ j
  rw [← he', ← map_pow e, ← map_pow e, h']

end Nyll.NeukirchUchida.Positive
