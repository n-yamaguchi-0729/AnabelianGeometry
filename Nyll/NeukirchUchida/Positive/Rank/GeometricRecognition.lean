/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricInertia
public import Nyll.NeukirchUchida.Positive.Rank.DecompositionFields
public import Nyll.NeukirchUchida.Positive.GeometricKernel
public import Nyll.NeukirchUchida.Positive.PrimeDimension

/-! # Arithmetic realization from geometric point stabilizers -/

public section

universe u

open IntermediateField Nyll.NeukirchUchida.Cyclotomic

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) [Algebra k A] [IsScalarTower k K A]

include l in
/-- One-sided inclusions of stabilizers on an open subgroup after an
arbitrary extension of constants suffice for the original arithmetic
isomorphism. Only pro-ℓ elements and separable points are tested. -/
theorem realization_iff_primary_over_constants {ℓ p : ℕ} [Fact p.Prime] [CharP K p]
    [Fact ℓ.Prime] (hne : ℓ ≠ p) {D : IntermediateField K A}
    (hD : D ≤ constantExtension k K A) (J : OpenSubgroup Gal(A/D)) (e : B ≃+* A) :
    (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ g ∈ J, IsPElement ℓ g → ∀ b ∈ separableClosure L B,
        φ (g.restrictScalars K) b = b → g (e b) = e b := by
  refine ⟨fun h g _ _ b _ hb ↦ e.symm_apply_eq.mp ((h (g.restrictScalars K) b).symm.trans hb),
    fun h ↦ ?_⟩
  apply (realization_iff_decomposition_fields k l φ e hne).mpr
  intro u
  obtain ⟨g, hg, hp, hn, hi⟩ := u.property.primary_over_constants hne hD J
  refine ⟨_, hi, (isPElement_restrictScalars_iff D g).mpr hp, hn, fun b hs hb ↦ ?_⟩
  apply h g hg hp b hs
  apply (mem_fixedField_iff _ _).mp hb
  apply (divisorialEquiv_decomposition k l φ u _).mp
  obtain ⟨t, _, ht⟩ := (u.val.mem_inertiaSubgroupIn_iff K).mp hi
  exact ht ▸ t.property

variable [Algebra l B]

local notation "E" => constantExtension k K A
local notation "F" => constantExtension l L B

/-- An embedding of the separable closure tested just on one open
subgroup of the geometric group extends to an arithmetic realization.
This works for every compatible restriction to geometric groups. -/
theorem realization_iff_geometric_embedding {ℓ p : ℕ} [Fact p.Prime] [CharP K p]
    [Fact ℓ.Prime] (hne : ℓ ≠ p) (ψ : Gal(A/E) ≃ₜ* Gal(B/F))
    (hψ : ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K))
    (J : OpenSubgroup Gal(A/E)) (i : separableClosure L B →+* A) :
    (∃ e : B ≃+* A, (∀ x : separableClosure L B, e x = i x) ∧
      ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ g ∈ J, IsPElement ℓ g → ∀ b : separableClosure L B,
        ψ g b = b → g (i b) = i b := by
  constructor
  · rintro ⟨e, he, h⟩ g hg hp b hb
    rw [← he]
    apply (realization_iff_primary_over_constants k l φ hne (le_refl E) J e).mp h
      g hg hp b b.property
    rw [← hψ]
    exact hb
  intro h
  let T := separableClosure L B
  have : IsAlgClosure T B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) T⟩
  let _ : Algebra l T := ((algebraMap L T).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower l L T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  have ht := lift_trdeg_add_eq l L T
  rw [trdeg_eq_zero (R := L), Cardinal.lift_zero, add_zero, trdeg_nat_of_iso k l φ hd,
    Cardinal.lift_natCast] at ht
  obtain ⟨e, he⟩ := extend_equal_dimension (B := B) k l hd
    (Cardinal.lift_eq_natCast_iff.mp ht.symm) i
  refine ⟨e, he, (realization_iff_primary_over_constants k l φ hne (le_refl E) J e).mpr ?_⟩
  intro g hg hp b hb hfix
  rw [← hψ] at hfix
  have he' : e b = i ⟨b, hb⟩ := he ⟨b, hb⟩
  rw [he']
  exact h g hg hp ⟨b, hb⟩ hfix

end Nyll.NeukirchUchida.Positive
