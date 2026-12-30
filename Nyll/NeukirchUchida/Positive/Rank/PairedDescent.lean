/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.NormalDescent
public import Nyll.NeukirchUchida.Positive.Rank.PairedInertia
public import Nyll.NeukirchUchida.Positive.Rank.RankDescent

/-! # Descending the correspondence of full-rank decomposition groups -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Horizontal (ValueIndependent)

universe u v

variable {K L : Type*} {A : Type u} {B : Type v} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {d : ℕ}

/-- A valuation of the closure with at least `d` independent values
on the indicated ground field. -/
def ValueRankAtLeast (K : Type*) [Field K] [Algebra K A] (d : ℕ)
    (U : ValuationSubring A) : Prop :=
  ∃ x : Fin d → Kˣ, ValueIndependent (U.comap (algebraMap K A)) x

variable [IsAlgClosure K A] [IsAlgClosure L B]
    {U : ValuationSubring A} {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP L p]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]

private theorem descend_pairing (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (hr : ValueRankAtLeast K d U) (hd : Algebra.trdeg k K = d) (he : Algebra.trdeg l L = d)
    {D : Type u} {C : Type v} [Field D] [Field C] [Algebra K D] [Algebra L C]
    [FiniteDimensional K D] [FiniteDimensional L C] [Normal K D] [Normal L C]
    (i : D →+* A) (j : C →+* B)
    (hi : ∀ z, algebraMap K A z = i (algebraMap K D z))
    (hj : ∀ z, algebraMap L B z = j (algebraMap L C z))
    (h : ∀ g : Gal(A/K), (∀ z, g (i z) = i z) ↔ ∀ y, φ g (j y) = j y)
    {ℓ : ℕ} [Fact ℓ.Prime] {ζ : D} {ξ : C} (ho : Odd ℓ)
    (hne : ℓ ≠ p) (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ) :
    ∃ W : ValuationSubring B, ValueRankAtLeast L d W ∧
      ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L := by
  let _ : Algebra D A := i.toAlgebra
  let _ : Algebra C B := j.toAlgebra
  have : IsScalarTower K D A := IsScalarTower.of_algebraMap_eq hi
  have : IsScalarTower L C B := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure D A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) D⟩
  have : IsAlgClosure C B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) C⟩
  obtain ⟨ψ, hψ⟩ := restrict_absolute (D := D) (C := C) φ h
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  let _ : Algebra l C := ((algebraMap L C).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower l L C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : CharP D p := charP_of_injective_ringHom (algebraMap K D).injective p
  have : CharP C p := charP_of_injective_ringHom (algebraMap L C).injective p
  have : Algebra.EssFiniteType l C := Algebra.EssFiniteType.comp l L C
  obtain ⟨x, hx⟩ := hr
  have hx' : ValueIndependent ((U.comap i).comap (algebraMap K D)) x := by
    rw [ValuationSubring.comap_comap, ← show algebraMap K A = i.comp (algebraMap K D)
      from RingHom.ext hi]
    exact hx
  have hxD := independent_comap hx'
  have hd' := trdeg_finite_level (D := D) k hd
  have he' := trdeg_finite_level (D := C) l he
  obtain ⟨W, ⟨y, hy⟩, hI⟩ := paired_above_roots (U := U) k l ψ ho hne hζ hξ hxD hd'
  have hD := decomposition_of_level_inertia (p := p) φ hψ l hI hy he'
  have hψ' (s : Gal(B/C)) : (ψ.symm s).restrictScalars K = φ.symm (s.restrictScalars L) := by
    apply φ.injective
    rw [← hψ, ψ.apply_symm_apply, φ.apply_symm_apply]
  have hI' (s : Gal(B/C)) : s ∈ W.inertiaSubgroupIn C ↔ ψ.symm s ∈ U.inertiaSubgroupIn D := by
    rw [hI, ψ.apply_symm_apply]
  have hD' := decomposition_of_level_inertia (p := p) φ.symm hψ' k hI' hxD hd'
  refine ⟨W, ?_, fun g ↦ ⟨fun hg ↦ hD ⟨g, hg⟩, fun hg ↦ ?_⟩⟩
  · exact (rank_restrict_tower (W := W) (L := L) C).mpr ⟨y, hy⟩
  · have h' : φ.symm (φ g) ∈ U.decompositionSubgroup K := hD' ⟨φ g, hg⟩
    rwa [φ.symm_apply_apply] at h'

include p l in
/-- Decomposition groups at full rank correspond without
adjoining roots of unity to the original fields. -/
theorem full_decomposition_pair (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (hr : ValueRankAtLeast K d U) (hd : Algebra.trdeg k K = d) :
    ∃ W : ValuationSubring B, ValueRankAtLeast L d W ∧
      ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L := by
  obtain ⟨ℓ, hl, hℓ⟩ := Nat.exists_infinite_primes (p + 3)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : ℓ ≠ p := by omega
  obtain ⟨D, C, m, ⟨ζ, hζ⟩, ξ, hξ⟩ := matched_roots φ hne hne
  have he : Algebra.trdeg l L = d := by
    have ht := trdeg_eq_of_iso k l φ
    rw [hd, Cardinal.lift_natCast] at ht
    exact Cardinal.lift_inj.mp (ht.symm.trans (Cardinal.lift_natCast d).symm)
  exact descend_pairing k l φ hr hd he (sepLevelMap D) (sepLevelMap C)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fixes_level m)
    (hℓ.odd_of_ne_two (by omega)) hne hζ hξ

end Nyll.NeukirchUchida.Positive
