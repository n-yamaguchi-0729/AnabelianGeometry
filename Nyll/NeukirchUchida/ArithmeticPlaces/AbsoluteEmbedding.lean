/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Conjugation
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Absolute Galois groups of number fields inside the rational group

Restriction of scalars is continuous for the Krull topologies. Its image is
the fixing subgroup of the embedded number field and is open. We allow a
change of the chosen algebraic closure at the same time.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open IntermediateField
open Topology

variable (K : Type*) {A B : Type*} [Field K] [Field A] [Field B] [NumberField K]
    [CharZero B] [Algebra K B] [IsAlgClosure K B]

include K in
/-- An algebraic closure of a number field is also one of the rationals. -/
theorem isAlgClosure_rat : IsAlgClosure ℚ B := by
  have : Algebra.IsAlgebraic K B := IsAlgClosure.isAlgebraic
  exact ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K B⟩

private theorem continuous_restrictScalars :
    Continuous (AlgEquiv.restrictScalarsHom ℚ : Gal(B/K) →* Gal(B/ℚ)) := by
  have : Algebra.IsAlgebraic K B := IsAlgClosure.isAlgebraic
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, Filter.Tendsto]
  intro s hs
  obtain ⟨E, hE, he⟩ := (krullTopology_mem_nhds_one_iff ℚ B s).mp hs
  have hfin : FiniteDimensional K (adjoin K (E : Set B)) := by
    have hfg : Algebra.EssFiniteType ℚ E := inferInstance
    obtain ⟨t, rfl⟩ := essFiniteType_iff.mp hfg
    rw [adjoin_adjoin_right]
    exact finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨_, hfin, fun σ hσ ↦ he ?_⟩
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx ↦
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x (subset_adjoin _ _ hx)

omit [IsAlgClosure K B] in
private theorem open_restrictScalars_range :
    IsOpen (Set.range (AlgEquiv.restrictScalarsHom ℚ : Gal(B/K) →* Gal(B/ℚ))) := by
  let f := IsScalarTower.toAlgHom ℚ K B
  have : FiniteDimensional ℚ f.fieldRange := f.toLinearMap.finiteDimensional_range
  have he : Set.range (AlgEquiv.restrictScalarsHom ℚ : Gal(B/K) →* Gal(B/ℚ)) =
      (f.fieldRange.fixingSubgroup : Set Gal(B/ℚ)) := by
    ext σ
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨τ, rfl⟩ _ ⟨x, rfl⟩
      exact τ.commutes x
    intro h
    exact ⟨AlgEquiv.ofCommutes (e := σ.toRingEquiv) (fun x ↦ h (f x) ⟨x, rfl⟩), rfl⟩
  rw [he]
  exact fixingSubgroup_isOpen _

variable [CharZero A] (e : B ≃+* A)

/-- Use a chosen isomorphism of algebraic closures to view the Galois group
of a number field inside the absolute Galois group of the rationals. -/
noncomputable def absoluteEmbedding : Gal(B/K) →* Gal(A/ℚ) :=
  (conjugation (RingEquiv.refl ℚ) e.symm (fun q ↦ map_ratCast e.symm q)).toMulEquiv.toMonoidHom.comp
    (AlgEquiv.restrictScalarsHom ℚ)

omit [IsAlgClosure K B] in
/-- Evaluation in the common closure. -/
theorem absoluteEmbedding_apply (σ : Gal(B/K)) (x : A) :
    absoluteEmbedding K e σ x = e (σ (e.symm x)) := rfl

/-- The embedding into the absolute Galois group of the rationals is open. -/
theorem absoluteEmbedding_isOpenEmbedding : IsOpenEmbedding (absoluteEmbedding K e) := by
  have : IsAlgClosure ℚ B := isAlgClosure_rat K
  have h : IsOpenEmbedding (AlgEquiv.restrictScalarsHom ℚ : Gal(B/K) →* Gal(B/ℚ)) :=
    ⟨((continuous_restrictScalars K).isClosedEmbedding
      (AlgEquiv.restrictScalarsHom_injective ℚ)).isEmbedding, open_restrictScalars_range K⟩
  exact (conjugation (RingEquiv.refl ℚ) e.symm
    (fun q ↦ map_ratCast e.symm q)).toHomeomorph.isOpenEmbedding.comp h

/-- The topological group isomorphism with the open image. -/
noncomputable def absoluteEquivRange : Gal(B/K) ≃ₜ* (absoluteEmbedding K e).range :=
  let h := absoluteEmbedding_isOpenEmbedding K e
  let φ := MonoidHom.ofInjective h.injective
  have hc : Continuous φ.symm := by
    apply h.isInducing.continuous_iff.mpr
    have he : (absoluteEmbedding K e) ∘ φ.symm = Subtype.val :=
      funext fun x ↦ congrArg Subtype.val (φ.apply_symm_apply x)
    rw [he]
    exact continuous_subtypeVal
  ⟨φ, h.continuous.subtype_mk _, hc⟩

/-- The isomorphism onto the image has the same underlying action. -/
@[simp] theorem absoluteEquivRange_apply (σ : Gal(B/K)) :
    (absoluteEquivRange K e σ).val = absoluteEmbedding K e σ := rfl

end Nyll.NeukirchUchida.ArithmeticPlaces
