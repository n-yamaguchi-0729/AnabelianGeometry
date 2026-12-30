/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.StableLevels

/-! # Nontrivial prime inertia at every full-rank valuation -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal Nyll.NeukirchUchida.Cyclotomic
open RamificationTheory.HilbertRamification.ValuationSubring
open HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {d : ℕ} {x : Fin d → Kˣ}
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]

/-- The integral rank of the restricted valuation is the same at
every finite level, regardless of ramification. -/
theorem full_basis_at_level (hx : ValueIndependent (U.comap (algebraMap K A)) x)
    (hd : Algebra.trdeg k K = d)
    (D : Type*) [Field D] [Algebra K D] [Algebra D A] [IsScalarTower K D A]
    [FiniteDimensional K D] : Nonempty (ValueBasis (U.comap (algebraMap D A)) d) := by
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have hi : ValueIndependent ((U.comap (algebraMap D A)).comap (algebraMap K D)) x := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K D A]
    exact hx
  exact full_value_basis k (independent_comap hi) (trdeg_finite_level (D := D) k hd).le

/-- Coarsenings still have finitely generated free value group,
also on any finite extension of the original field. -/
theorem coarsening_basis_at_level {S : ValuationSubring A} (hs : S ≤ U)
    (hx : ValueIndependent (S.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d)
    (D : Type*) [Field D] [Algebra K D] [Algebra D A] [IsScalarTower K D A]
    [FiniteDimensional K D] : ∃ r, Nonempty (ValueBasis (U.comap (algebraMap D A)) r) := by
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have hi : ValueIndependent ((S.comap (algebraMap D A)).comap (algebraMap K D)) x := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K D A]
    exact hx
  have he : S.comap (algebraMap D A) ≤ U.comap (algebraMap D A) := fun _ h ↦ hs h
  obtain ⟨N, hn, hb⟩ :=
    bounded_values k (independent_comap hi) (trdeg_finite_level (D := D) k hd).le
  refine basis_of_bounded (x := fun i ↦ Units.map (algebraMap K D).toMonoidHom (x i)) hn ?_
  intro a
  obtain ⟨e, he'⟩ := hb a
  exact ⟨e, ValuationSubring.unitGroup_le_unitGroup.mpr he he'⟩

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

include hℓ in
private theorem indivisible_at_level (b : ValueBasis (U.comap (algebraMap K A)) d)
    (hu : U.comap (algebraMap K A) ≠ ⊤) :
    ∃ a : K, ∀ c : K, U.valuation (algebraMap K A (c ^ ℓ)) ≠
      U.valuation (algebraMap K A a) := by
  obtain ⟨a, ha⟩ := b.indivisible hu
  refine ⟨a, fun c he ↦ ?_⟩
  have hc : c ≠ 0 := by
    intro e
    rw [e, zero_pow hℓ.out.ne_zero, map_zero, map_zero] at he
    exact U.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr a.ne_zero) he.symm
  apply ha ℓ hℓ.out.one_lt
  refine ⟨(Units.mk0 c hc)⁻¹, ?_⟩
  rw [ValuationSubring.mem_unitGroup_iff]
  apply (U.valuation_comap_isEquiv (algebraMap K A)).eq_one_iff_eq_one.mp
  change U.valuation (algebraMap K A (↑(a * (Units.mk0 c hc)⁻¹ ^ ℓ) : K)) = 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_pow, ← div_eq_mul_inv, map_div₀, map_div₀, he]
  exact div_self (U.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr a.ne_zero))

variable [IsAlgClosure K A] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- Every nontrivial coarsening of a full-rank valuation has
nontrivial primary inertia after adjoining roots of unity. -/
theorem coarsening_witness {S : ValuationSubring A} (hs : S ≤ U)
    (hne : ℓ ≠ p) (hu : U ≠ ⊤)
    (hx : ValueIndependent (S.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d) :
    ∃ t ∈ U.inertiaSubgroup K, IsPElement ℓ t.val ∧ t.val ≠ 1 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have hc := (Nat.coprime_primes hp.out hℓ.out).mpr hne.symm
  have := neZero_cast A hc
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A 1
  rw [pow_one] at hζ
  let F := IntermediateField.adjoin K {ζ}
  have : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral ζ)
  have : IsAlgClosure F A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  have : CharP F p := charP_of_injective_ringHom (algebraMap K F).injective p
  have := neZero_cast F hc
  let z : F := ⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩
  have hz : IsPrimitiveRoot z ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap F A) hζ (algebraMap F A).injective
  obtain ⟨_, ⟨b⟩⟩ := coarsening_basis_at_level k hs hx hd F
  obtain ⟨_, ha⟩ := indivisible_at_level (ℓ := ℓ) (U := U) b
    (fun e ↦ hu (U.eq_top_of_comap_eq_top e))
  obtain ⟨g, hi, y, hm, he⟩ := inertia_prime_orbit hz ha
  have hs : ∀ v ∈ U, U.valuation (g.val.restrictScalars K v - v) < 1 := by
    intro v hv
    exact U.mem_nonunits_iff.mp ((mem_inertiaGroup_iff_sub_mem_nonunits U g).mp hi ⟨v, hv⟩)
  obtain ⟨s, hs', he'⟩ := inertia_of_difference hs
  have hsy : (s.val ^ ℓ) y = y := by
    rw [he']
    change ((AlgEquiv.restrictScalarsHom K g.val) ^ ℓ) y = y
    rw [← map_pow]
    exact he
  obtain ⟨t, ht, hp, h⟩ := primary_of_orbit s hs' (x := y) (by rw [he']; exact hm) hsy
  exact ⟨t, ht, hp, fun e ↦ h (by rw [e]; rfl)⟩

/-- Full-rank valuations have nontrivial primary
inertia for every prime away from the characteristic. -/
theorem full_witness (hne : ℓ ≠ p) (hu : U ≠ ⊤)
    (hx : ValueIndependent (U.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d) :
    ∃ t ∈ U.inertiaSubgroup K, IsPElement ℓ t.val ∧ t.val ≠ 1 := by
  exact coarsening_witness k le_rfl hne hu hx hd

end Nyll.NeukirchUchida.Positive
