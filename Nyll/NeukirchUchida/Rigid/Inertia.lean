/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Primary
public import Nyll.NeukirchUchida.Horizontal.InertiaCriterion
public import Nyll.ValuedFieldTheory.Ramification.ClosedSubgroups

/-!
# Pro-p witnesses for ramified Kummer classes

At a place of residue characteristic zero the inertia elements of pro-p order
detect every ramified p-power radical, including in nondiscrete value groups.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Nyll.NeukirchUchida.Cyclotomic
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    {p : ℕ} (U : ValuationSubring A) [CharZero (ResidueField U)]

omit [IsAlgClosure K A] in
/-- In residue characteristic zero inertia acts trivially on all roots of unity. -/
theorem fixes_inertia {t : U.decompositionSubgroup K} (ht : t ∈ U.inertiaSubgroup K)
    {m : ℕ} [NeZero m] : Fixes t.val m := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  intro z hz
  apply inertia_fixes_unit_radical K U (n := m) _ _ t ht
  · rw [← pow_eq_one_iff_of_nonneg zero_le (NeZero.ne m), ← map_pow, hz, map_one]
  · intro g
    rw [← map_pow, hz, map_one]

/-- Every nontrivial inertia action on a p-power radical of a base element
is detected already by an element of pro-p order. -/
theorem primary_inertia (hp : p.Prime) {n : ℕ} (x : Kˣ) {u : A}
    (hu : u ^ (p ^ n) = algebraMap K A x)
    (hx : ¬∃ a : Kˣ, x * a ^ (p ^ n) ∈ (U.comap (algebraMap K A)).unitGroup) :
    ∃ t ∈ U.inertiaSubgroup K, IsPElement p t.val ∧ t.val u ≠ u := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← inertia_fixes_iff_unit_rep K U x hu] at hx
  push Not at hx
  obtain ⟨g, hg, hm⟩ := hx
  have hu₀ : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.ne_zero)] at hu
    exact (map_ne_zero _).mpr x.ne_zero hu.symm
  let r := g.val u / u
  have hr : r ^ (p ^ n) = 1 := by
    unfold r
    rw [div_pow, ← map_pow, hu, g.val.commutes, div_self ((map_ne_zero _).mpr x.ne_zero)]
  have he : (g.val ^ (p ^ n)) u = u := by
    rw [pow_apply_of_fixed_ratio (show g.val u = r * u from (div_mul_cancel₀ _ hu₀).symm)
      (fixes_inertia U hg r hr), hr, one_mul]
  obtain ⟨_, ⟨t, ht, rfl⟩, hp', hn⟩ := exists_primary_moving hp
    (inertiaGroupInAut_isClosed K U) (show g.val ∈ inertiaGroupInAut K U from ⟨g, hg, rfl⟩) hm he
  exact ⟨t, ht, hp', hn⟩

end Nyll.NeukirchUchida.Rigid
