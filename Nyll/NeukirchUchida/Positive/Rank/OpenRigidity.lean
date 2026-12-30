/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorAction
public import Nyll.NeukirchUchida.Positive.Rank.CoarsePair
public import Nyll.NeukirchUchida.Horizontal.LevelAction

/-! # An open subgroup rigidity criterion in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p ℓ : ℕ} [Fact p.Prime] [CharP A p]

private theorem action_on_rank_one [IsGalois K A] [Fact ℓ.Prime] (hne : ℓ ≠ p)
    {θ : Gal(A/K) →* Gal(A/K)} (hi : Function.Injective θ)
    (h : ∀ (H : OpenSubgroup Gal(A/K)) (g : Gal(A/K)), g ∈ H → θ g ∈ H)
    {U : ValuationSubring A} (hu : IsCoatom U) {τ : Gal(A/K)}
    (ht : τ ∈ U.decompositionSubgroup K) (hp : IsPElement ℓ τ) (hn : τ ≠ 1)
    (hf : ∀ n : ℕ, Fixes τ (ℓ ^ n)) (g : Gal(A/K)) :
    g⁻¹ * θ g ∈ U.decompositionSubgroup K := by
  have hd (V : ValuationSubring A) {t : Gal(A/K)} (ht : t ∈ V.decompositionSubgroup K) :
      θ t ∈ V.decompositionSubgroup K :=
    Horizontal.mem_closed_of_preserves_open (fun H ↦ h H t)
      (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed K V) ht
  have hp' : IsPElement ℓ (θ τ) := by
    intro H
    obtain ⟨n, hn⟩ := hp H
    exact ⟨n, by rw [← map_pow]; exact h H _ hn⟩
  have hn' : θ τ ≠ 1 := (map_ne_one_iff θ hi).mpr hn
  have hf' (n : ℕ) : Fixes (θ τ) (ℓ ^ n) :=
    mem_rootStabilizer.mp (h (rootStabilizer K A (ℓ ^ n)) _ (mem_rootStabilizer.mpr (hf n)))
  have hc : g * τ * g⁻¹ ∈ (g • U).decompositionSubgroup K := by
    change (g * τ * g⁻¹) • (g • U) = g • U
    refine (mul_smul (g * τ) g⁻¹ (g • U)).trans ?_
    refine (congrArg ((g * τ) • ·) (inv_smul_smul g U)).trans ?_
    exact (mul_smul g τ U).trans (congrArg (g • ·) (show τ • U = U from ht))
  have hh : θ (g * τ * g⁻¹) • (g • U) = g • U := hd _ hc
  rw [map_mul, map_mul, map_inv] at hh
  have hh := (mul_smul (θ g) (θ τ) ((θ g)⁻¹ • g • U)).symm.trans
    ((mul_smul (θ g * θ τ) (θ g)⁻¹ (g • U)).symm.trans hh)
  have hm : θ τ ∈ ((θ g)⁻¹ • (g • U)).decompositionSubgroup K := eq_inv_smul_iff.mpr hh
  apply (U.decompositionSubgroup K).inv_mem_iff.mp
  change (g⁻¹ * θ g)⁻¹ • U = U
  rw [mul_inv_rev, inv_inv]
  refine (mul_smul (θ g)⁻¹ g U).trans ?_
  exact unique_of_tower hne hp' hn' hf' (Rigid.smul_coatom _ (Rigid.smul_coatom g hu))
    hu hm (hd U ht)

variable (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Infinite K]

local notation "P" => perfectClosure K A

include k in
/-- An injective endomorphism of the Galois group over the
perfection that leaves each open subgroup invariant is the identity.
No continuity of the endomorphism is needed. -/
theorem eq_of_preserves_open_perfection {θ : Gal(A/P) →* Gal(A/P)} (hi : Function.Injective θ)
    (h : ∀ (H : OpenSubgroup Gal(A/P)) (g : Gal(A/P)), g ∈ H → θ g ∈ H)
    (g : Gal(A/P)) : θ g = g := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  obtain ⟨q, hq, hK, _⟩ := common_prime_of_iso k k (ContinuousMulEquiv.refl Gal(A/K))
  have : CharP A q := charP_of_injective_ringHom (algebraMap K A).injective q
  obtain ⟨m, hm, hp⟩ := Nat.exists_infinite_primes (q + 1)
  have : Fact m.Prime := ⟨hp⟩
  have hne : m ≠ q := by omega
  rw [eq_comm, ← inv_mul_eq_one]
  apply (map_eq_one_iff (perfectionGalois K A) (perfectionGalois K A).injective).mp
  apply eq_one_of_fixes_divisors k
  intro U hu
  obtain ⟨d, hd⟩ := hu.dimension
  obtain ⟨S, hs, x, hx⟩ := hu.refinement hd
  obtain ⟨s, hI, hτ, hn⟩ := coarsening_witness k hs hne hu.coatom.1 hx hd
  let e := (perfectionGalois K A).symm
  have hfix := fixes_tower_of_inertia (p := q) (ℓ := m)
    ((U.mem_inertiaSubgroupIn_iff K).mpr ⟨s, hI, rfl⟩)
  exact action_on_rank_one hne hi h hu.coatom (τ := e s.val) s.property (hτ.map e)
    ((map_ne_one_iff e e.injective).mpr hn) hfix g

end Nyll.NeukirchUchida.Positive
