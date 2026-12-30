/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.InvariantOrder
public import Nyll.NeukirchUchida.Positive.PowerWitness
public import Nyll.NeukirchUchida.Positive.MovingRoots
public import Nyll.NeukirchUchida.Positive.OrderObstruction
public import Nyll.NeukirchUchida.Positive.Aperiodic

/-! # The trivial orientation detects the characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField AbFaithfulness WithZero Nyll.NeukirchUchida.Cyclotomic

variable {k K S : Type*} [Field k] [Field K] [Field S]
    [Algebra k K] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    [Algebra.EssFiniteType k K] [Finite k] [Infinite K] [IsSepClosure K S]
    {ℓ : ℕ} [hp : Fact ℓ.Prime] [NeZero (ℓ : S)]

local notation "E" => constantExtension k K S

omit [Algebra k K] [IsScalarTower k K S] [Algebra.EssFiniteType k K]
    [Finite k] [Infinite K] in
private theorem action_trivial (hf : FormalHilbert90 (1 : Orientation ℓ Gal(S/K)))
    {s : ℕ} (hs : 1 ≤ s) (v : E →* ℤᵐ⁰) {x : K} (hx : x ≠ 0)
    (hn : ¬(ℓ : ℤ) ^ s ∣ log (v (algebraMap K E x))) {g : Gal(S/K)}
    (hg : g ∈ rootStabilizer K S (ℓ ^ s)) (e : Gal(E/K))
    (he : ∀ y : E, (e y : S) = g y) (hv : ∀ y, v (e y) = v y) (r : ℕ) :
    Fixes g (ℓ ^ r) := by
  have hE (t : Gal(S/E)) (i : ℕ) : Fixes t (ℓ ^ i) := by
    intro z hz
    exact t.commutes (⟨z, root_mem_constantExtension (pow_pos hp.out.pos _) hz⟩ : E)
  have : IsSepClosed S := IsSepClosure.sep_closed K
  have : NeZero ((ℓ ^ (s + r) : ℕ) : S) := by
    rw [Nat.cast_pow]
    exact ⟨pow_ne_zero _ (NeZero.ne _)⟩
  obtain ⟨a, -, ha⟩ := KummerAction.cyclotomic_exponent g.toRingEquiv (ℓ ^ (s + r))
  obtain ⟨y, b, c, hy, hb, hc⟩ := power_witness hf hs
    (fun t ↦ mem_rootStabilizer.mpr (hE t s)) (fun _ ht ↦ mem_rootStabilizer.mp ht)
    (fun t ↦ hE t (s + r)) hg e he ha hx
  have hm := exponent_congruent v hp.out ((map_ne_zero _).mpr hx) hy
    ((map_ne_zero _).mpr hy) (hv y) hn hb hc
  intro z hz
  have hz' : z ^ ℓ ^ (s + r) = 1 := by rw [Nat.add_comm, pow_add, pow_mul, hz, one_pow]
  exact (ha z hz').trans ((pow_eq_pow_of_modEq hm hz).trans (pow_one z))

include k in
/-- For an infinite finitely generated field over a finite field, the
trivial orientation fails formal Hilbert 90 at every invertible prime. -/
theorem not_trivial_of_invertible :
    ¬ FormalHilbert90 (1 : Orientation ℓ Gal(S/K)) := by
  intro hf
  obtain ⟨x, ht⟩ := Aperiodic.exists_of_infinite k K ℓ
  have hx := ht.transcendental k
  obtain ⟨v, t, hv, ht', hu⟩ := invariant_order (S := S) hx
  let b := log (v (algebraMap K E x))
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt b.natAbs hp.out.one_lt
  have hs' : 1 ≤ s := Nat.pos_of_ne_zero fun he ↦ by
    rw [he, pow_zero] at hs
    exact hv (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)))
  have hn : ¬(ℓ : ℤ) ^ s ∣ b := by
    intro hd
    have hd' : ℓ ^ s ∣ b.natAbs := (Int.natCast_dvd).mp (by rw [Nat.cast_pow]; exact hd)
    exact hv (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd' hs))
  have : Finite t := ht'
  obtain ⟨J, hJ⟩ := exists_open_fixedField K t
  obtain ⟨g, r, z, hg, hz, hgz⟩ := moves_primary_root (k := k)
    (J ⊓ rootStabilizer K S (ℓ ^ s)) hp.out
  obtain ⟨e, he, h⟩ := hu g (fun y hy ↦ (mem_fixedField_iff _ _).mp (hJ hy) g hg.1)
  exact hgz (action_trivial hf hs' v hx.ne_zero hn hg.2 e he h r z hz)

end Nyll.NeukirchUchida.Positive
