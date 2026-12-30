/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PairProfiles
public import Nyll.NeukirchUchida.Positive.SparseResidues
public import Nyll.NeukirchUchida.Positive.Rank.DivisorFrobenius
public import Nyll.NeukirchUchida.Positive.Rank.PointedProfiles

/-! # Reconstruction by interpolating pairs of functions -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Horizontal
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

variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] {d : ℕ}
    (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ))
    (f : ∀ u : Divs k K A,
      ResidueField (divisorialEquiv k l φ u).val ≃+* ResidueField u.val)
    (hf : ∀ u : Divs k K A, RealizesResidue φ u.val (divisorialEquiv k l φ u).val (f u))

omit [Infinite L] [IsAlgClosure L B] [Algebra.EssFiniteType l L] [CharP L p] in
/-- A divisor in dimension at least two has a nonconstant
residue even before extension of its residue field. -/
theorem exists_aperiodic_residue {W : ValuationSubring B} (h : IsDivisorial l
    (W.comap (algebraMap L B))) (hL : Algebra.trdeg l L = ↑(d + 2 : ℕ)) :
    ∃ x, AperiodicResidue p W x := by
  let X := ResidueField (W.comap (algebraMap L B))
  obtain ⟨a, hX, ht⟩ := h.residue (d := d + 1) hL
  have : Infinite X := by
    by_contra! hfin
    have hz : Algebra.trdeg l X = 0 := trdeg_eq_zero
    exact Nat.succ_ne_zero d (Nat.cast_eq_zero.mp (ht.symm.trans hz))
  obtain ⟨x, hx⟩ := Aperiodic.exists_of_infinite l X p
  let j := algebraMap X (ResidueField W)
  obtain ⟨y, hy⟩ := residue_surjective (j x)
  refine ⟨y, y.property, ?_⟩
  change Aperiodic p (residue W y)
  rw [hy]
  exact hx.map_embedding j

include hd in
private theorem embedding_of_pairs (v : Divs k K A)
    (h : ∀ b c, AperiodicResidue p (w v) b → AperiodicResidue p (w v) c →
      InterpolatesPair f p b c) :
    ∃ i : B →+* A, ∀ u : Divs k K A, (w u) ≤ u.val.comap i := by
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hd' : 1 < Algebra.trdeg k K := by
    rw [hd, ← Nat.cast_one (R := Cardinal)]
    exact Nat.cast_lt.mpr (by omega)
  have hw (u : Divs k K A) : ∃ x, AperiodicResidue p (w u) x :=
    exists_aperiodic_residue l p (divisorialEquiv k l φ u).property (trdeg_nat_of_iso k l φ hd)
  have hdet (a d : A) (h' : ∀ u : Divs k K A, ∀ ha : a ∈ u.val, ∃ hd : d ∈ u.val,
      Related p (residue u.val ⟨a, ha⟩) (residue u.val ⟨d, hd⟩)) : Related p a d :=
    (frobenius_iff_divisors k p hd' a d).mpr fun U hu ↦ h' ⟨U, hu⟩
  obtain ⟨m, n, hm⟩ := simultaneous_of_pairs f v hdet hw h
  choose r hr using fun u ↦ adjust_residue k l φ p f u (m u) (n u)
  refine embedding_of_aperiodic_residues (hw v) (fun u : Divs k K A ↦ u.val) (fun u ↦ w u)
    ?_ ?_ (fun u ↦ (r u).toRingHom) ?_
  · intro s hs
    obtain ⟨U, hu, hU⟩ := integral_divisor_above (K := K) k s hs
    exact ⟨⟨U, hu⟩, hU⟩
  · intro s hs
    obtain ⟨W, hw, hW⟩ := integral_divisor_above (K := L) l s hs
    obtain ⟨u, hu⟩ := (divisorialEquiv k l φ).surjective ⟨W, hw⟩
    exact ⟨u, by rw [hu]; exact hW⟩
  · intro b hb
    obtain ⟨a, ha⟩ := hm b hb
    refine ⟨a, fun u ↦ (ha u).1, fun u hx hy ↦ ?_⟩
    have : CharP (ResidueField u.val) p := residue_charP _
    exact iterateFrobenius_inj _ p (n u) ((hr u _).symm.trans ((ha u).2 hx hy))

include hd hf in
/-- In dimension at least two it suffices to interpolate any two
functions with nonconstant reduction at a fixed divisor. The lifts
and all local Frobenius shifts may be chosen anew for each pair. -/
theorem realization_iff_two_functions (v : Divs k K A) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ b c, AperiodicResidue p (w v) b → AperiodicResidue p (w v) c →
        InterpolatesPair f p b c := by
  constructor
  · rintro ⟨e, he⟩ b c _ _
    refine ⟨e b, e c, fun u ↦ ?_⟩
    have h := (realization_iff_divisors k l φ e).mp he u
    obtain ⟨r, hr⟩ := pullback_residue_equiv e u.val (w u) h
    obtain ⟨i, j, hij⟩ := divisor_residue_orbit k l φ p hd f hf he u hr
    have hm (x : B) : MatchesReduction p (f u) x (e x) i j := by
      refine ⟨?_, fun _ hx ↦ ?_⟩
      · rw [h]
        exact Iff.rfl
      exact (hij _).trans (congrArg (· ^ p ^ j) (hr x hx).choose_spec)
    exact ⟨i, j, hm b, hm c⟩
  intro h
  obtain ⟨i, hi⟩ := embedding_of_pairs k l φ p hd f v h
  have hs := surjective_equal_dimension k l hd (trdeg_nat_of_iso k l φ hd) i
  let e := RingEquiv.ofBijective i ⟨i.injective, hs⟩
  refine ⟨e, (realization_iff_divisors k l φ e).mpr fun u ↦ ?_⟩
  have hn : u.val.comap e.toRingHom ≠ ⊤ := by
    intro ht
    apply u.property.coatom.1
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (show y ∈ u.val.comap e.toRingHom from ht.symm ▸ ValuationSubring.mem_top y)
  have hle : (w u) ≤ u.val.comap e.toRingHom := hi u
  exact hle.eq_of_not_lt (fun hlt ↦ hn ((divisorialEquiv k l φ u).property.coatom.2 _ hlt))

end Nyll.NeukirchUchida.Positive
