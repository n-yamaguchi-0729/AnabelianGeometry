/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Decomposition
public import Nyll.NeukirchUchida.Positive.Tame.OddRoots
public import Nyll.NeukirchUchida.Positive.Tame.ResidueRoots

/-! # An intrinsic criterion for full inertia, including wild inertia -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Nyll.NeukirchUchida.Cyclotomic
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {U : ValuationSubring A} (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "P" => perfectClosure K A
local notation "R" => ResidueField (U.comap (algebraMap K A))
local notation "S" => ResidueField (U.comap (algebraMap P A))

include k p in
/-- Perfection does not change the finite residue field of a place. -/
theorem residue_perfection (hu : U ≠ ⊤) : Nonempty (R ≃+* S) := by
  have hv : U.comap (algebraMap K A) ≠ ⊤ := fun e ↦ hu (U.eq_top_of_comap_eq_top e)
  have := finite_curve_residue k _ hv
  let : Algebra R S := Horizontal.residueAlgebra K (U.comap (algebraMap P A))
  have : CharP R p := residue_charP (U.comap (algebraMap K A))
  have : CharP S p := charP_of_injective_ringHom (algebraMap R S).injective p
  refine ⟨RingEquiv.ofBijective (algebraMap R S) ⟨(algebraMap R S).injective, fun z ↦ ?_⟩⟩
  obtain ⟨n, y, hy⟩ := residue_powers (p := p) (K := K) U z
  obtain ⟨b, hb⟩ := (iterateFrobeniusEquiv R p n).surjective y
  refine ⟨b, iterateFrobenius_inj S p n ?_⟩
  rw [iterateFrobeniusEquiv_def] at hb
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, hb]
  exact hy

include k in
/-- A group test for an arbitrary nonnegative power of arithmetic
Frobenius. Only the decomposition subgroup and the prime are required. -/
theorem curve_frobenius_iff (hu : U ≠ ⊤) (g : U.decompositionSubgroup K) (i : ℕ) :
    (∀ z : ResidueField U, residueAction K U g z = z ^ p ^ i) ↔
      ∀ ℓ : ℕ, ℓ.Prime → Odd ℓ → ℓ ≠ p → ∀ (s : Gal(A/K)) (t : U.decompositionSubgroup K)
        (q : ℕ), PowerPair ℓ s t.val q →
          IsPElement p (g.val * t.val * g.val⁻¹ * (t.val ^ p ^ i)⁻¹) := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  constructor
  · intro hg ℓ hℓ ho hne s t q h
    have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨V, v, hv, he⟩ := h.inertia ho hne
    have hv' : V ≠ ⊤ := proper_of_inertia hv (he.symm ▸ h.ne_one)
    have hV : t.val ∈ V.decompositionSubgroup K := he ▸ v.property
    have hVU := unique_of_tower hne h.primary h.ne_one (h.fixes ho)
      (curve_coatom (K := K) k hv') (curve_coatom (K := K) k hu) hV t.property
    subst V
    exact residue_commutator g (t := t) ((Subtype.ext he : v = t) ▸ hv) hg
  intro h
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  obtain ⟨e⟩ := residue_perfection (K := K) k (p := p) hu
  have hv : U.comap (algebraMap K A) ≠ ⊤ := fun h ↦ hu (U.eq_top_of_comap_eq_top h)
  have := finite_curve_residue k _ hv
  have : Finite S := Finite.of_surjective e e.surjective
  have := Horizontal.isAlgClosure_residueField (perfectClosure K A) U
  have := Horizontal.isAlgClosed_residueField U
  have : CharP (ResidueField U) p := residue_charP U
  let f := iterateFrobeniusEquiv (ResidueField U) p i
  suffices (residueAction K U g).trans f.symm = 1 by
    intro z
    have hz : f.symm (residueAction K U g z) = z := DFunLike.congr_fun this z
    exact f.symm_apply_eq.mp hz
  apply fixed_by_odd_roots (p := p) (S)
  intro ℓ hℓ ho hne n z hz
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨t, hi, ht, hn⟩ := curve_witness (K := K) k hne hu
  obtain ⟨s, q, ha⟩ := (inertia_iff_pair k ho hne t.val).mp ⟨⟨U, t, hi, rfl⟩, hn, ht⟩
  exact f.symm_apply_eq.mpr
    (residue_tower hne g hi ht hn (ha.fixes ho) (h ℓ hℓ ho hne s t q ha) n z hz)

include k in
/-- The full inertia group is detected inside its decomposition group
by commutators with the second elements of expanding pairs. The prime
is recoverable from the whole group by the abelian torsion criterion. -/
theorem curve_inertia_iff (hu : U ≠ ⊤) (g : U.decompositionSubgroup K) :
    g ∈ U.inertiaSubgroup K ↔
      ∀ ℓ : ℕ, ℓ.Prime → Odd ℓ → ℓ ≠ p → ∀ (s : Gal(A/K)) (t : U.decompositionSubgroup K)
        (q : ℕ), PowerPair ℓ s t.val q → IsPElement p (g.val * t.val * g.val⁻¹ * t.val⁻¹) := by
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff]
  change (∀ z : ResidueField U, residueAction K U g z = z) ↔ _
  simpa only [pow_zero, pow_one] using curve_frobenius_iff k (p := p) hu g 0

end Nyll.NeukirchUchida.Positive
