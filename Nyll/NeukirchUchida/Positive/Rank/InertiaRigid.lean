/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FullWitness
public import Nyll.ValuedFieldTheory.Ramification.InertiaSubgroup

/-! # Rigidity of full-rank inertia in an algebraic closure -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal (ValueIndependent)
open HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U V : ValuationSubring A} {p ℓ : ℕ}

/-- A description of ambient inertia independent of the choice of
base field. -/
theorem mem_inertia_iff_difference {g : Gal(A/K)} :
    g ∈ U.inertiaSubgroupIn K ↔ ∀ x ∈ U, U.valuation (g x - x) < 1 := by
  rw [U.mem_inertiaSubgroupIn_iff K]
  refine ⟨?_, inertia_of_difference⟩
  rintro ⟨t, ht, rfl⟩ x hx
  exact U.mem_nonunits_iff.mp ((mem_inertiaGroup_iff_sub_mem_nonunits U t).mp ht ⟨x, hx⟩)

/-- Inertia inclusions persist over arbitrary intermediate fields. -/
theorem inertia_le_tower (h : U.inertiaSubgroupIn K ≤ V.inertiaSubgroupIn K)
    (D : Type*) [Field D] [Algebra K D] [Algebra D A] [IsScalarTower K D A] :
    U.inertiaSubgroupIn D ≤ V.inertiaSubgroupIn D := by
  intro g hg
  have hK : g.restrictScalars K ∈ U.inertiaSubgroupIn K :=
    mem_inertia_iff_difference.mpr ((mem_inertia_iff_difference (g := g)).mp hg)
  exact mem_inertia_iff_difference.mpr
    ((mem_inertia_iff_difference (g := g.restrictScalars K)).mp (h hK))

section EqualUniverse

universe u

variable {D E : Type u} [Field D] [Field E] [Algebra D E]
    {W R : ValuationSubring E} [Fact p.Prime] [CharP E p] [hℓ : Fact ℓ.Prime]

include p hℓ in
/-- Inertia inclusion implies the unit test for any prime exponent
over the same field. -/
theorem fixes_units_of_inertia_le (h : W.inertiaSubgroupIn D ≤ R.inertiaSubgroupIn D) :
    FixesUnitRadicals (ContinuousMulEquiv.refl Gal(E/D)) W ℓ (R.comap (algebraMap D E)) := by
  intro a ha z hz s hs
  obtain ⟨t, ht, he⟩ := (R.mem_inertiaSubgroupIn_iff D).mp
    (h ((W.mem_inertiaSubgroupIn_iff D).mpr ⟨s, hs, rfl⟩))
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hu : R.valuation z = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hℓ.out.ne_zero).mp
    rw [← map_pow, hz]
    exact (R.valuation_comap_isEquiv (algebraMap D E)).eq_one_iff_eq_one.mpr
      ha
  change s.val z = z
  rw [← he]
  exact inertia_fixed_unit (p := p) (ℓ := ℓ) hu t ht (by rw [hz, AlgEquiv.commutes])

end EqualUniverse

variable [IsAlgClosure K A] [hp : Fact p.Prime] [CharP K p]
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    {d : ℕ} {x : Fin d → Kˣ}

include p in
/-- Inertia of a full-rank valuation is contained in no other
valuation's inertia. No assumptions are made on the second valuation. -/
theorem eq_of_full_inertia_le (hx : ValueIndependent (U.comap (algebraMap K A)) x)
    (hd : Algebra.trdeg k K = d)
    (h : U.inertiaSubgroupIn K ≤ V.inertiaSubgroupIn K) : U = V := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  obtain ⟨ℓ, hl, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hc := (Nat.coprime_primes hp.out hℓ).mpr (by omega)
  have := neZero_cast A hc
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A 1
  rw [pow_one] at hζ
  apply SetLike.ext
  intro z
  let D := IntermediateField.adjoin K ({ζ, z} : Set A)
  have : FiniteDimensional K D := IntermediateField.finiteDimensional_adjoin
    (fun a _ ↦ Algebra.IsIntegral.isIntegral a)
  have : IsAlgClosure D A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  have : CharP D p := charP_of_injective_ringHom (algebraMap K D).injective p
  have := neZero_cast D hc
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ξ : D := ⟨ζ, IntermediateField.subset_adjoin _ _ (Or.inl rfl)⟩
  have hξ : IsPrimitiveRoot ξ ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap D A) hζ (algebraMap D A).injective
  obtain ⟨b⟩ := full_basis_at_level (U := U) k hx hd D
  obtain ⟨_, hb⟩ := basis_values b
  have hv := fixes_units_of_inertia_le (ℓ := ℓ) (p := p) (inertia_le_tower h D)
  have he := (fixes_units_of_inertia_le (ℓ := ℓ) (p := p)
    (le_refl (U.inertiaSubgroupIn D))).unique k hξ hξ (hb ℓ)
      (trdeg_finite_level (D := D) k hd).le hv
  exact SetLike.ext_iff.mp he ⟨z, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

end Nyll.NeukirchUchida.Positive
