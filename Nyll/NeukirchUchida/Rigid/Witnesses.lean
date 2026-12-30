/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Conjugator
public import Nyll.NeukirchUchida.Rigid.Inertia
public import Nyll.NeukirchUchida.Rigid.PowerPair
public import Nyll.NeukirchUchida.Horizontal.Tame

/-!
# Power relations inside a horizontal decomposition group

A single conjugator works for every inertia element at the same place.
Any class without a unit representative mod a power of two supplies a
nontrivial inertia target for the rank-one recognition theorem.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    (U : ValuationSubring A) [CharZero (ResidueField U)]

local notation "D" => U.decompositionSubgroup K
local notation "I" => U.inertiaSubgroup K

/-- Every element of the decomposition group sends each inertia element
into the procyclic group it generates. -/
theorem inertia_normalized {t : U.decompositionSubgroup K} (ht : t ∈ I)
    (g : Gal(A/K)) (hg : g ∈ D) :
    g * t.val * g⁻¹ ∈ (Subgroup.zpowers t.val).topologicalClosure := by
  have hh : PowerCongruence g t.val 1 1 :=
    inertia_powerCongruence U ⟨g, hg⟩ t ht (by decide) (by
      intro z hz
      rw [pow_one] at hz
      rw [hz, map_one, one_pow])
  refine closure_mono ?_ hh
  rintro _ ⟨n, -, rfl⟩
  exact (Subgroup.zpowers t.val).pow_mem (Subgroup.mem_zpowers _) _

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (i : Ω →+* A)
    {p : ℕ}

/-- In every residue characteristic zero decomposition group with open arithmetic
image one can test all pro-p inertia elements using one conjugator. -/
theorem power_conjugator (hp : p.Prime)
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ))) :
    ∃ s ∈ D, IsPElement p s ∧ Fixes s 4 ∧
      ∀ t ∈ I, PowerCongruence s t.val 1 4 ∧
        ∃ a m : ℕ, PowerCongruence s t.val a (p ^ m) ∧ ¬a ≡ 1 [MOD p ^ m] := by
  obtain ⟨s, hs, hp', hf, m, hm⟩ := exists_conjugator i hp
    (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K U) ho
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a, ha⟩ := root_exponent s (p ^ m)
  refine ⟨s, hs, hp', hf, fun t ht ↦ ⟨?_, a, m, ?_, ?_⟩⟩
  · exact inertia_powerCongruence U ⟨s, hs⟩ t ht (by decide) fun z hz ↦
      (hf z hz).trans (pow_one z).symm
  · exact inertia_powerCongruence U ⟨s, hs⟩ t ht (pow_pos hp.pos _) ha
  · intro he
    exact hm (fun z hz ↦ (ha z hz).trans ((pow_eq_pow_of_modEq he hz).trans (pow_one z)))

/-- A power pair with prescribed pro-2 inertia generator. -/
theorem power_pair_of_inertia
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    {t : U.decompositionSubgroup K} (ht : t ∈ I) (hp : IsPElement 2 t.val) :
    ∃ s ∈ D, Fixes s 4 ∧ PowerPair s t.val := by
  obtain ⟨s, hs, hs', hf, he⟩ := power_conjugator U i Nat.prime_two ho
  exact ⟨s, hs, hf, hs', hp, (he t ht).1, (he t ht).2⟩

/-- A nontrivial power pair moving a prescribed ramified radical. -/
theorem exists_power_pair
    (ho : IsOpen ((D).map (constantsAction K i) : Set Gal(Ω/ℚ)))
    {n : ℕ} (x : Kˣ) {u : A} (hu : u ^ (2 ^ n) = algebraMap K A x)
    (hx : ¬∃ a : Kˣ, x * a ^ (2 ^ n) ∈ (U.comap (algebraMap K A)).unitGroup) :
    ∃ t ∈ I, t.val u ≠ u ∧ Fixes t.val 4 ∧ ∃ s ∈ D, Fixes s 4 ∧ PowerPair s t.val := by
  obtain ⟨t, ht, hp, hn⟩ := primary_inertia U Nat.prime_two x hu hx
  exact ⟨t, ht, hn, fixes_inertia U ht, power_pair_of_inertia U i ho ht hp⟩

end Nyll.NeukirchUchida.Rigid
