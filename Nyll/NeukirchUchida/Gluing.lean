/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FixedField
public import Mathlib.Data.Set.UnionLift

/-!
# Gluing the finite-level isomorphisms

Two elements of a Galois extension lie in a common open fixed field. This
suffices for all the algebraic operations and for testing equivariance.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
  [Algebra K A] [Algebra L B] (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- Every finite set in a Galois extension is fixed by an open subgroup. -/
theorem exists_open_fixedField (K : Type*) [Field K] [Algebra K A] [IsGalois K A]
    (s : Set A) [Finite s] :
    ∃ H : OpenSubgroup Gal(A/K), s ⊆ fixedField H.toSubgroup := by
  let F := FiniteGaloisIntermediateField.adjoin K s
  refine ⟨⟨F.toIntermediateField.fixingSubgroup, F.toIntermediateField.fixingSubgroup_isOpen⟩, ?_⟩
  change s ⊆ fixedField F.toIntermediateField.fixingSubgroup
  rw [InfiniteGalois.fixedField_fixingSubgroup]
  exact FiniteGaloisIntermediateField.subset_adjoin K s

/-- The finite extension corresponding to the image of an open subgroup. -/
abbrev imageFixedField (H : OpenSubgroup Gal(A/K)) : IntermediateField L B :=
  fixedField (H.toSubgroup.map φ.toMulEquiv.toMonoidHom)

private theorem common_level [IsGalois L B] (x y : B) :
    ∃ H : OpenSubgroup Gal(A/K), x ∈ imageFixedField φ H ∧ y ∈ imageFixedField φ H := by
  obtain ⟨J, hJ⟩ := exists_open_fixedField L ({x, y} : Set B)
  refine ⟨J.comap φ.toMulEquiv.toMonoidHom (map_continuous φ), ?_⟩
  apply Set.pair_subset_iff.mp
  exact hJ.trans (fixedField_le (Subgroup.map_comap_le _ _))

/-- Compatible field embeddings glue uniquely to an equivariant embedding. The local
equivariance test is required only when both elements lie at the given level. -/
theorem existsUnique_glueHom [IsGalois L B]
    (f : ∀ H : OpenSubgroup Gal(A/K), imageFixedField φ H →+* fixedField H.toSubgroup)
    (hres : ∀ H J, H ≤ J → ∀ x : imageFixedField φ J, ∀ y : imageFixedField φ H,
      (x : B) = y → (f J x : A) = f H y)
    (hact : ∀ H (g : Gal(A/K)) (x y : imageFixedField φ H),
      φ g x = y → g (f H x) = f H y) :
    ∃! e : B →+* A, (∀ H (x : imageFixedField φ H), e x = f H x) ∧
      ∀ (g : Gal(A/K)) (x : B), e (φ g x) = g (e x) := by
  let S := fun H ↦ (imageFixedField φ H : Set B)
  have cover : ⋃ H, S H = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨H, hx, -⟩ := common_level φ x x
    exact Set.mem_iUnion.mpr ⟨H, hx⟩
  let F : B → A := Set.liftCover S (fun H x ↦ (f H x : A)) (by
    intro H J x hx hy
    have hz : x ∈ imageFixedField φ (H ⊓ J) :=
      fixedField_le (Subgroup.map_mono (OpenSubgroup.toSubgroup_le.mpr inf_le_left)) hx
    exact (hres _ _ inf_le_left ⟨x, hx⟩ ⟨x, hz⟩ rfl).trans
      (hres _ _ inf_le_right ⟨x, hy⟩ ⟨x, hz⟩ rfl).symm) cover
  have hF (H) (x : imageFixedField φ H) : F x = f H x :=
    Set.liftCover_coe (S := S) (i := H) x
  let e : B →+* A := {
    toFun := F
    map_one' := (hF ⊤ 1).trans (by rw [map_one, IntermediateField.coe_one])
    map_zero' := (hF ⊤ 0).trans (by rw [map_zero, IntermediateField.coe_zero])
    map_mul' x y := by
      obtain ⟨H, hx, hy⟩ := common_level φ x y
      change F (x * y) = F x * F y
      exact (hF H (⟨x, hx⟩ * ⟨y, hy⟩)).trans (by
        rw [map_mul, IntermediateField.coe_mul, ← hF, ← hF])
    map_add' x y := by
      obtain ⟨H, hx, hy⟩ := common_level φ x y
      change F (x + y) = F x + F y
      exact (hF H (⟨x, hx⟩ + ⟨y, hy⟩)).trans (by
        rw [map_add, IntermediateField.coe_add, ← hF, ← hF]) }
  refine ⟨e, ⟨hF, ?_⟩, ?_⟩
  · intro g x
    obtain ⟨H, hx, hy⟩ := common_level φ x (φ g x)
    exact ((hF H ⟨_, hy⟩).trans
      (hact H g ⟨_, hx⟩ ⟨_, hy⟩ rfl).symm).trans (congrArg g (hF H ⟨_, hx⟩).symm)
  · intro e' he'
    apply RingHom.ext
    intro x
    obtain ⟨H, hx, -⟩ := common_level φ x x
    exact (he'.1 H ⟨x, hx⟩).trans (hF H ⟨x, hx⟩).symm

/-- A compatible family extends uniquely to the ambient fields. The local
equivariance test is required only when both elements lie at the given level. -/
theorem existsUnique_glue [IsGalois K A] [IsGalois L B]
    (f : ∀ H : OpenSubgroup Gal(A/K), imageFixedField φ H ≃+* fixedField H.toSubgroup)
    (hres : ∀ H J, H ≤ J → ∀ x : imageFixedField φ J, ∀ y : imageFixedField φ H,
      (x : B) = y → (f J x : A) = f H y)
    (hact : ∀ H (g : Gal(A/K)) (x y : imageFixedField φ H),
      φ g x = y → g (f H x) = f H y) :
    ∃! e : B ≃+* A, (∀ H (x : imageFixedField φ H), e x = f H x) ∧
      ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  obtain ⟨e, ⟨he, heq⟩, hu⟩ :=
    existsUnique_glueHom φ (fun H ↦ (f H).toRingHom) hres hact
  have hsurj : Function.Surjective e := by
    intro a
    obtain ⟨H, ha⟩ := exists_open_fixedField K ({a} : Set A)
    obtain ⟨x, hx⟩ := (f H).surjective ⟨a, ha rfl⟩
    exact ⟨x, (he H x).trans (congrArg Subtype.val hx)⟩
  let E := RingEquiv.ofBijective e ⟨e.injective, hsurj⟩
  refine ⟨E, ⟨he, fun g x ↦ E.eq_symm_apply.mpr (heq g x)⟩, ?_⟩
  rintro E' ⟨hE', heq'⟩
  apply RingEquiv.toRingHom_injective
  exact hu E'.toRingHom ⟨hE', fun g x ↦ E'.eq_symm_apply.mp (heq' g x)⟩

end Nyll.NeukirchUchida
