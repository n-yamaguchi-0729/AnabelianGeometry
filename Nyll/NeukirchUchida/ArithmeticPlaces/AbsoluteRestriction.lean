/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# Restriction along a chosen embedding

An embedding of algebraic closures gives a continuous map of Galois
groups. The image is closed, and its fixed field consists of the
elements whose images belong to the larger base.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- Restrict automorphisms along an intertwining square of field embeddings. -/
theorem exists_restriction [Algebra K L] [IsGalois K A] [Algebra.IsAlgebraic L B]
    (j : A →+* B) (hj : ∀ x : K, j (algebraMap K A x) = algebraMap L B (algebraMap K L x)) :
    ∃ r : Gal(B/L) →ₜ* Gal(A/K), ∀ σ x, j (r σ x) = σ (j x) := by
  classical
  let _ : Algebra K B := Algebra.compHom B (algebraMap K L)
  have : IsScalarTower K L B := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A B := j.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun x ↦ (hj x).symm
  let f := IsScalarTower.toAlgHom K A B
  let r : Gal(B/L) →* Gal(A/K) :=
    (AlgEquiv.restrictNormalHom A).comp (AlgEquiv.restrictScalarsHom K)
  have hr (σ : Gal(B/L)) (x : A) : j (r σ x) = σ (j x) :=
    (σ.restrictScalars K).restrictNormal_commutes A x
  refine ⟨⟨r, ?_⟩, hr⟩
  refine continuous_of_continuousAt_one r ?_
  rw [ContinuousAt, map_one, Filter.Tendsto]
  intro s hs
  obtain ⟨E, hE, he⟩ := (krullTopology_mem_nhds_one_iff K A s).mp hs
  have hfin : FiniteDimensional L (adjoin L (E.map f : Set B)) := by
    have hfg : Algebra.EssFiniteType K E := inferInstance
    obtain ⟨t, rfl⟩ := essFiniteType_iff.mp hfg
    rw [adjoin_map, adjoin_adjoin_right]
    exact finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨_, hfin, fun σ hσ ↦ he ?_⟩
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx ↦
    j.injective <| (hr σ x).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _
      (subset_adjoin _ _ ⟨x, hx, rfl⟩))

/-- To lie in the image it suffices to fix the elements mapping into the
larger base field. -/
theorem mem_restriction_range [IsGalois K A] [IsGalois L B]
    (r : Gal(B/L) →ₜ* Gal(A/K)) (j : A →+* B) (hr : ∀ σ x, j (r σ x) = σ (j x))
    (τ : Gal(A/K)) (h : ∀ x : A, j x ∈ Set.range (algebraMap L B) → τ x = x) :
    τ ∈ r.toMonoidHom.range := by
  let H : ClosedSubgroup Gal(A/K) :=
    ⟨r.toMonoidHom.range, (isCompact_range (map_continuous r)).isClosed⟩
  change τ ∈ H.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply h
  rw [← mem_bot, ← InfiniteGalois.fixedField_bot, mem_fixedField_iff]
  intro σ _
  exact (hr σ x).symm.trans (congrArg j
    ((mem_fixedField_iff _ _).mp hx (r σ) ⟨σ, rfl⟩))

end Nyll.NeukirchUchida.ArithmeticPlaces
