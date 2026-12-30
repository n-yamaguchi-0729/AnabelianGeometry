/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.SeparableGalois
public import Nyll.NeukirchUchida.Positive.Tame.Difference
public import Nyll.NeukirchUchida.ConjugateSquare
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer
public import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
public import Nyll.ValuedFieldTheory.Ramification.InertiaSubgroup
import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.BaseChange

/-! # Valuations under restriction to the standard separable closure -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open ValuationSubring HilbertRamification.ValuationSubring
open scoped Pointwise

variable (K A : Type*) [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]

/-- Embed the standard separable closure in the chosen algebraic closure. -/
def standardSepMap : SeparableClosure K →ₐ[K] A := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  exact (separableClosure K A).val.comp
    (IsSepClosure.equiv K (SeparableClosure K) (separableClosure K A)).toAlgHom

/-- Restrict to the standard separable closure, used by reciprocity. -/
def standardSepGalois : Gal(A/K) ≃ₜ* Gal(SeparableClosure K/K) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  exact (separableGalois K A).trans (GaloisLevel.changeModel
    (IsSepClosure.equiv K (SeparableClosure K) (separableClosure K A)))

variable {K A}

/-- Equivariance of the comparison with the standard separable closure. -/
theorem standardSepMap_apply (g : Gal(A/K)) (x : SeparableClosure K) :
    standardSepMap K A (standardSepGalois K A g x) = g (standardSepMap K A x) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let i := IsSepClosure.equiv K (SeparableClosure K) (separableClosure K A)
  change (i (i.symm (separableGalois K A g (i x))) : A) = g (i x)
  rw [i.apply_symm_apply, separableGalois_apply]

private theorem sep_power (K : Type*) [Field K] [Algebra K A] [IsAlgClosure K A] (x : A) :
    ∃ n : ℕ, ∃ y : SeparableClosure K,
      standardSepMap K A y = x ^ ringExpChar (separableClosure K A) ^ n := by
  let S := separableClosure K A
  have : IsPurelyInseparable S A := separableClosure.isPurelyInseparable K A
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem S (ringExpChar S) x
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let i := IsSepClosure.equiv K (SeparableClosure K) S
  refine ⟨n, i.symm y, ?_⟩
  change (i (i.symm y) : A) = _
  rw [i.apply_symm_apply]
  exact hy

variable (U : ValuationSubring A)

local notation "S" => separableClosure K A
local notation "p" => ringExpChar S
local notation "i" => standardSepMap K A
local notation "V" => ValuationSubring.comap U (AlgHom.toRingHom (standardSepMap K A))

/-- Restriction to the standard separable closure preserves decomposition groups. -/
theorem standardSepGalois_decomposition (g : Gal(A/K)) :
    standardSepGalois K A g ∈ (V).decompositionSubgroup K ↔ g ∈ U.decompositionSubgroup K := by
  rw [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff, SetLike.ext_iff,
    ← Subgroup.inv_mem_iff (x := g), MulAction.mem_stabilizer_iff, SetLike.ext_iff]
  simp only [mem_inv_pointwise_smul_iff, mem_comap]
  change (∀ y, (i) (standardSepGalois K A g y) ∈ U ↔ (i) y ∈ U) ↔
    ∀ x, g x ∈ U ↔ x ∈ U
  simp only [standardSepMap_apply]
  refine ⟨fun h x ↦ ?_, fun h y ↦ h _⟩
  obtain ⟨n, y, hy⟩ := sep_power K x
  have he := h y
  rw [hy, map_pow] at he
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (expChar_pos S p).ne'⟩
  exact ⟨fun hx ↦ Horizontal.mem_of_pow_mem U ((he.mp (U.pow_mem hx _))),
    fun hx ↦ Horizontal.mem_of_pow_mem U (he.mpr (U.pow_mem hx _))⟩

/-- Restriction to the standard separable closure preserves full inertia,
including in the inseparable case. -/
theorem standardSepGalois_inertia (g : Gal(A/K)) :
    standardSepGalois K A g ∈ (V).inertiaSubgroupIn K ↔ g ∈ U.inertiaSubgroupIn K := by
  rw [(V).mem_inertiaSubgroupIn_iff K, U.mem_inertiaSubgroupIn_iff K]
  constructor
  · rintro ⟨s, hs, he⟩
    apply inertia_of_difference
    intro x hx
    obtain ⟨n, y, hy⟩ := sep_power K x
    have hy' : y ∈ V := show (i) y ∈ U from hy.symm ▸ U.pow_mem hx _
    have hm : s.val y - y ∈ (V).nonunits :=
      (mem_inertiaGroup_iff_sub_mem_nonunits (V) s).mp hs ⟨y, hy'⟩
    rw [he, mem_nonunits_comap_iff] at hm
    change (i) (standardSepGalois K A g y - y) ∈ U.nonunits at hm
    rw [map_sub, standardSepMap_apply, hy] at hm
    have : ExpChar A p := expChar_of_injective_ringHom (algebraMap S A).injective p
    rw [← pow_lt_one_iff (pow_ne_zero n (expChar_pos S p).ne'), ← map_pow,
      sub_pow_expChar_pow, ← map_pow]
    exact U.mem_nonunits_iff.mp hm
  · rintro ⟨s, hs, rfl⟩
    apply inertia_of_difference
    intro y hy
    rw [← ValuationSubring.mem_nonunits_iff, mem_nonunits_comap_iff]
    change (i) (standardSepGalois K A s.val y - y) ∈ U.nonunits
    rw [map_sub, standardSepMap_apply]
    exact (mem_inertiaGroup_iff_sub_mem_nonunits U s).mp hs ⟨(i) y, hy⟩

end Nyll.NeukirchUchida.Positive
