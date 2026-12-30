/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FullWitness
public import Nyll.NeukirchUchida.Positive.Rank.ResidueLift

/-! # Transport of residue Frobenius and full inertia -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Nyll.NeukirchUchida.Cyclotomic
open Horizontal (ValueIndependent)
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {U : ValuationSubring A} {W : ValuationSubring B}
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    {d : ℕ} {x : Fin d → Kˣ} [Finite (ResidueField (W.comap (algebraMap L B)))]

private theorem residue_prime_tower {ℓ q a : ℕ} [Fact ℓ.Prime]
    (ho : Odd ℓ) (hne : ℓ ≠ p) (g t : W.decompositionSubgroup L)
    {s : Gal(B/L)} (h : PowerPair ℓ s t.val q)
    (hc : IsPElement p (g.val * t.val * g.val⁻¹ * (t.val ^ a)⁻¹))
    (n : ℕ) (z : ResidueField W) (hz : z ^ ℓ ^ n = 1) :
    residueAction L W g z = z ^ a := by
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  obtain ⟨V, v, hv, he⟩ := h.inertia ho hne
  have ht := inertia_at_finite_residue (p := p) t v hv he
  exact residue_tower hne g ht h.primary h.ne_one (h.fixes ho) hc n z hz

/-- An inclusion of decomposition groups at full rank preserves
every nonnegative power of arithmetic residue Frobenius. -/
theorem full_residue_action (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hu : U ≠ ⊤)
    (hx : ValueIndependent (U.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d)
    (hD : ∀ g : U.decompositionSubgroup K, φ g.val ∈ W.decompositionSubgroup L)
    (g : U.decompositionSubgroup K) (i : ℕ)
    (hg : ∀ z : ResidueField U, residueAction K U g z = z ^ p ^ i) :
    ∀ z : ResidueField W, residueAction L W ⟨φ g.val, hD g⟩ z = z ^ p ^ i := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : Finite (ResidueField (U.comap (algebraMap K A))) :=
    finite_residue_of_full_values k hx hd.le
  apply finite_residue_frobenius
  intro ℓ hℓ ho hne n z hz
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨t, hi, ht, hn⟩ := full_witness k hne hu hx hd
  obtain ⟨s, q, h⟩ := exists_pair_of_finite_residue hne t hi ht hn
  refine residue_prime_tower (a := p ^ i) ho hne ⟨φ g.val, hD g⟩ ⟨φ t.val, hD t⟩
    (h.map φ) ?_ n z hz
  have hc := (residue_commutator (p := p) (a := p ^ i) g hi hg).map φ
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at hc
  exact hc

include p in
/-- The same inclusion preserves all of inertia, including its
wild part, even if the inertia elements have no prime order. -/
theorem full_inertia_image (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hu : U ≠ ⊤)
    (hx : ValueIndependent (U.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d)
    (hD : ∀ g : U.decompositionSubgroup K, φ g.val ∈ W.decompositionSubgroup L)
    (g : U.decompositionSubgroup K) (hg : g ∈ U.inertiaSubgroup K) :
    (⟨φ g.val, hD g⟩ : W.decompositionSubgroup L) ∈ W.inertiaSubgroup L := by
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff] at hg ⊢
  change ∀ z : ResidueField U, residueAction K U g z = z at hg
  change ∀ z : ResidueField W, residueAction L W ⟨φ g.val, hD g⟩ z = z
  simpa only [pow_zero, pow_one] using full_residue_action k φ hu hx hd hD g 0
    (by simpa only [pow_zero, pow_one] using hg)

end Nyll.NeukirchUchida.Positive
