/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FrobeniusDensity
public import Nyll.NeukirchUchida.Positive.Rank.FullFrobenius

/-! # Transporting residue Frobenius to algebraic constants -/

public section

universe u

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {p : ℕ} [Fact p.Prime]

include p in
/-- A residue power law lifts verbatim to all roots of unity in the ambient field.
No assumptions on the rank or the perfection of the base field are needed. -/
theorem residue_power_on_torsion [CharP A p] (g : U.decompositionSubgroup K)
    {q : ℕ} (hg : ∀ z : ResidueField U, residueAction K U g z = z ^ q)
    {n : ℕ} (hn : 0 < n) {x : A} (hx : x ^ n = 1) : g.val x = x ^ q := by
  let _ : Algebra (ZMod p) A := ZMod.algebra _ _
  have := trivial_on_finite (ZMod p) U
  have ha {a : A} (h : a ^ n = 1) : IsAlgebraic (ZMod p) a :=
    IsAlgebraic.of_pow hn (h.symm ▸ isAlgebraic_one)
  have hv : U.valuation x = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hn.ne').mp
    rw [← map_pow, hx, map_one]
  let y : U := ⟨x, (U.valuation_le_one_iff _).mp hv.le⟩
  have hz : residue U (g • y - y ^ q) = 0 := by
    rw [map_sub, map_pow, ResidueField.residue_smul]
    exact sub_eq_zero.mpr (hg _)
  have hlt : U.valuation (g.val x - x ^ q) < 1 :=
    (U.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp hz)
  by_contra he
  apply Valuation.transcendental_of_ne_one (ZMod p) _ (sub_ne_zero.mpr he) hlt.ne
  exact (ha (a := g.val x) (by rw [← map_pow, hx, map_one])).sub
    (ha (a := x ^ q) (by rw [pow_right_comm, hx, one_pow]))

variable {L B : Type*} [Field L] [Field B] [Algebra L B]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {d : ℕ}

include k l in
/-- In every open neighbourhood of a full-rank decomposition element there is
an element acting by the same positive power on both fields of constants. -/
theorem full_torsion_frobenius (hd : Algebra.trdeg k K = d)
    (hu : ValueRankAtLeast K d U) {O : Set Gal(A/K)} (ho : IsOpen O)
    (g : U.decompositionSubgroup K) (hg : g.val ∈ O) :
    ∃ s ∈ O, ∃ q : ℕ, 0 < q ∧
      (∀ {n : ℕ}, 0 < n → ∀ x : A, x ^ n = 1 → s x = x ^ q) ∧
      (∀ {n : ℕ}, 0 < n → ∀ y : B, y ^ n = 1 → φ s y = y ^ q) := by
  obtain ⟨r, hr, hK, hL⟩ := common_prime_of_iso k l φ
  obtain ⟨W, ⟨y, hy⟩, h, -⟩ := full_correspondence k l φ hd hu
  obtain ⟨x, hx⟩ := hu
  have : Finite (ResidueField (U.comap (algebraMap K A))) :=
    finite_residue_of_full_values k hx hd.le
  have : Finite (ResidueField (W.comap (algebraMap L B))) :=
    finite_residue_of_full_values l hy (trdeg_nat_of_iso k l φ hd).le
  have : CharP A r := charP_of_injective_ringHom (algebraMap K A).injective r
  have : CharP B r := charP_of_injective_ringHom (algebraMap L B).injective r
  obtain ⟨s, hs, a, ha⟩ := exists_residue_frobenius_mem_open (p := r) ho g hg
  have ht := full_residue_action k φ (proper_of_finite_residue (K := K)) hx hd
    (fun t ↦ (h _).mp t.property) s a ha
  exact ⟨s.val, hs, r ^ a, pow_pos hr.out.pos _,
    fun hn _ hz ↦ residue_power_on_torsion (p := r) s ha hn hz,
    fun hn _ hz ↦ residue_power_on_torsion (p := r) _ ht hn hz⟩

end Nyll.NeukirchUchida.Positive
