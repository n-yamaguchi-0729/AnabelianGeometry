/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.InertiaRigid
public import Nyll.NeukirchUchida.Positive.Rank.UnitNormalizer

/-! # Descending stabilizers from matched normal levels -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal (ValueIndependent)
open HilbertRamification.ValuationSubring
open scoped Pointwise

universe u

variable {K L : Type*} {D A : Type u} {C B : Type*}
    [Field K] [Field L] [Field D] [Field C] [Field A] [Field B]
    [Algebra K D] [Algebra L C] [Algebra K A] [Algebra L B] [Algebra D A] [Algebra C B]
    [IsScalarTower K D A] [IsScalarTower L C B] [Normal K D]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {ψ : Gal(A/D) ≃ₜ* Gal(B/C)}
    (hψ : ∀ s, (ψ s).restrictScalars L = φ (s.restrictScalars K))
    {U : ValuationSubring A} {W : ValuationSubring B}

include hψ in
private theorem conjugation_le
    (h : ∀ g : Gal(A/D), g ∈ U.inertiaSubgroupIn D ↔ ψ g ∈ W.inertiaSubgroupIn C)
    (g : U.decompositionSubgroup K) :
    W.inertiaSubgroupIn C ≤ (W.comap (φ g.val).toRingEquiv.toRingHom).inertiaSubgroupIn C := by
  intro r hr
  obtain ⟨f, rfl⟩ := ψ.surjective r
  obtain ⟨s, hs, rfl⟩ := (U.mem_inertiaSubgroupIn_iff D).mp ((h f).mpr hr)
  obtain ⟨t, ht, he⟩ := conjugates_level_inertia φ hψ g s hs
  obtain ⟨v, hv, ev⟩ := (W.mem_inertiaSubgroupIn_iff C).mp
    ((h _).mp ((U.mem_inertiaSubgroupIn_iff D).mpr ⟨t, ht, rfl⟩))
  let τ := (φ g.val).toRingEquiv.toRingHom
  apply (ValuationSubring.mem_inertiaSubgroupIn_iff _ _).mpr
  apply inertia_of_difference
  intro z hz
  apply (W.valuation_comap_isEquiv τ).lt_one_iff_lt_one.mp
  change W.valuation (φ g.val (ψ s.val z - z)) < 1
  rw [map_sub, he, ← ev]
  exact W.mem_nonunits_iff.mp ((mem_inertiaGroup_iff_sub_mem_nonunits W v).mp hv
    ⟨φ g.val z, hz⟩)

variable [IsAlgClosure C B] {p : ℕ} [Fact p.Prime] [CharP C p]
    (l : Type*) [Field l] [Finite l] [Algebra l C] [Algebra.EssFiniteType l C]
    {d : ℕ} {y : Fin d → Cˣ}

include hψ p in
/-- Equality of inertia at matched normal levels implies a
decomposition inclusion over the original base. -/
theorem decomposition_of_level_inertia
    (h : ∀ g : Gal(A/D), g ∈ U.inertiaSubgroupIn D ↔ ψ g ∈ W.inertiaSubgroupIn C)
    (hy : ValueIndependent (W.comap (algebraMap C B)) y) (hd : Algebra.trdeg l C = d)
    (g : U.decompositionSubgroup K) : φ g.val ∈ W.decompositionSubgroup L := by
  have he := eq_of_full_inertia_le (p := p) l hy hd (conjugation_le φ hψ h g)
  apply (W.decompositionSubgroup L).inv_mem_iff.mp
  change (φ g.val)⁻¹ • W = W
  apply SetLike.ext
  intro z
  rw [ValuationSubring.mem_inv_pointwise_smul_iff]
  exact (SetLike.ext_iff.mp he z).symm

end Nyll.NeukirchUchida.Positive
