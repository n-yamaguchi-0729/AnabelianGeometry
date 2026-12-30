/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Unique
public import Nyll.ValuedFieldTheory.Ramification.ClosedSubgroups

/-! # A group condition determining a rank-one decomposition group -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {g t : G}

/-- The element is a limit of conjugators sending a nonidentity power
into the closed subsemigroup of powers. -/
def PowerLimit (g t : G) : Prop :=
  g ∈ closure {s | ∃ n : ℕ, t ^ n ≠ 1 ∧
    s * t ^ n * s⁻¹ ∈ closure (Set.range fun i : ℕ ↦ t ^ i)}

/-- Limits of this kind are preserved by group isomorphisms. -/
theorem PowerLimit.map (h : PowerLimit g t) (φ : G ≃ₜ* H) : PowerLimit (φ g) (φ t) := by
  refine map_mem_closure φ.continuous h ?_
  rintro s ⟨n, hn, hs⟩
  refine ⟨n, by rw [← map_pow]; exact (map_ne_one_iff φ φ.injective).mpr hn, ?_⟩
  rw [← map_pow, ← map_inv, ← map_mul, ← map_mul]
  refine map_mem_closure φ.continuous hs ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i, (map_pow φ t i).symm⟩

open scoped Pointwise
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {U : ValuationSubring A} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {τ σ : Gal(A/K)}

/-- No ℓ-power iterate of a nonidentity primary element fixing
the tower can vanish in the absolute Galois group. -/
theorem primary_power_ne_one [NeZero (ℓ : A)] (hp : IsPElement ℓ τ) (hn : τ ≠ 1)
    (hf : ∀ n : ℕ, Fixes τ (ℓ ^ n)) (n : ℕ) : τ ^ (ℓ ^ n) ≠ 1 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨u, hu, hm⟩ := moved_radical hp hf hn
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u (pow_pos hℓ.out.pos n)
  have hu' : u ≠ 0 := fun e ↦ hm (by rw [e, map_zero])
  have hv' : v ≠ 0 := fun e ↦ hu' (by rw [← hv, e, zero_pow (pow_ne_zero _ hℓ.out.ne_zero)])
  have hr : (τ v / v) ^ (ℓ ^ (n + 1)) = 1 := by
    rw [div_pow, ← map_pow, pow_succ, pow_mul, hv, hu, div_self (pow_ne_zero _ hu')]
  intro e
  have he := pow_apply_of_fixed_ratio (div_mul_cancel₀ (τ v) hv').symm (hf _ _ hr) (ℓ ^ n)
  rw [e, AlgEquiv.one_apply, div_pow, ← map_pow, hv] at he
  exact hm ((div_eq_one_iff_eq hu').mp ((mul_eq_right₀ hv').mp he.symm))

/-- A limit of conjugators determines membership in the rank-one
decomposition group, including in the presence of wild inertia. -/
theorem PowerLimit.mem_decomposition {p : ℕ} [Fact p.Prime] [CharP A p] (hne : ℓ ≠ p)
    (h : PowerLimit σ τ) (hp : IsPElement ℓ τ) (hf : ∀ n : ℕ, Fixes τ (ℓ ^ n))
    (hU : IsCoatom U) (ht : τ ∈ U.decompositionSubgroup K) :
    σ ∈ U.decompositionSubgroup K := by
  refine closure_minimal ?_ (decompositionGroup_isClosed K U) h
  rintro g ⟨n, hn, hg⟩
  have h' : g * τ ^ n * g⁻¹ ∈ U.decompositionSubgroup K := by
    refine closure_minimal ?_ (decompositionGroup_isClosed K U) hg
    rintro _ ⟨i, rfl⟩
    exact Subgroup.pow_mem _ ht i
  have hd : τ ^ n ∈ (g⁻¹ • U).decompositionSubgroup K := by
    change τ ^ n • (g⁻¹ • U) = g⁻¹ • U
    have he : (g * τ ^ n * g⁻¹) • U = U := h'
    exact eq_inv_smul_iff.mpr ((mul_smul g (τ ^ n) (g⁻¹ • U)).symm.trans
      ((mul_smul (g * τ ^ n) g⁻¹ U).symm.trans he))
  apply (U.decompositionSubgroup K).inv_mem_iff.mp
  exact unique_of_tower hne (hp.pow n) hn (fun i ↦ (hf i).pow n)
    (Rigid.smul_coatom g⁻¹ hU) hU hd ((U.decompositionSubgroup K).pow_mem ht n)

end Nyll.NeukirchUchida.Positive
