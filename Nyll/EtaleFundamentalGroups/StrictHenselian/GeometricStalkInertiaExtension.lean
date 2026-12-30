/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkValuationInertia
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkPuncture

/-!
# The unramified local extension inside the chosen valuation

The actual geometric stalk generates its maximal ideal from the original
base. We retain this integral information alongside the inclusion of the
absolute Galois group of its fraction field in the original inertia group.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The strict local extension has the same uniformizer, and automorphisms
fixing its fraction field belong to the chosen inertia group. -/
theorem exists_geometricStalk_inertia_extension
    (R K Ω : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [Algebra R Ω] [IsScalarTower R K Ω]
    (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
    [IsLocalHom (algebraMap R V)] :
    ∃ (S : CommRingCat.{u}) (_ : IsDomain S) (_ : IsDiscreteValuationRing S)
      (_ : Algebra R S) (_ : Algebra S V) (_ : IsScalarTower R S V)
      (_ : IsLocalHom (algebraMap S V)) (_ : Algebra S Ω)
      (_ : IsScalarTower R S Ω) (_ : IsScalarTower S V Ω)
      (E : Type u) (_ : Field E) (_ : CharZero E) (_ : Algebra S E) (_ : IsFractionRing S E)
      (_ : Algebra E Ω) (_ : IsScalarTower S E Ω) (_ : Algebra K E) (_ : IsScalarTower K E Ω)
      (_ : IsAlgClosure E Ω),
      Function.Injective (algebraMap R S) ∧
      (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S ∧
      ∀ τ : Ω ≃ₐ[E] Ω, ∃ d : V.inertiaSubgroup K,
        ((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) = τ.restrictScalars K := by
  have hRΩ : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  have hRV : Function.Injective (algebraMap R V) := by
    intro a b hab
    apply hRΩ
    rw [IsScalarTower.algebraMap_apply R V Ω,
      IsScalarTower.algebraMap_apply R V Ω, hab]
  have : HenselianLocalRing V :=
    (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) Ω).toHenselianLocalRing
  have : IsAlgClosed (IsLocalRing.ResidueField V) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) Ω
  let δ : R →+* IsLocalRing.ResidueField V :=
    (IsLocalRing.residue V).comp (algebraMap R V)
  have : IsLocalHom δ := RingHom.isLocalHom_comp _ _
  let S : CommRingCat.{u} :=
    geometricStalk (Spec.map (CommRingCat.ofHom δ))
  have : IsDomain S := inferInstance
  have : IsDiscreteValuationRing S := geometricStalk_isDiscreteValuationRing δ
  let r : R →+* S := geometricStalkStructureMap δ
  let i : S →+* V := geometricStalkToHenselian (algebraMap R V)
  have hi : IsLocalHom i := geometricStalkToHenselian_isLocalHom (algebraMap R V)
  have hcomp : i.comp r = algebraMap R V :=
    geometricStalkToHenselian_comp_structure (algebraMap R V)
  have hinj : Function.Injective i :=
    geometricStalkToHenselian_injective (algebraMap R V) hRV
  have hI := geometricStalk_inertia_of_fixes R K Ω V
  have hmax : (IsLocalRing.maximalIdeal R).map r = IsLocalRing.maximalIdeal S :=
    geometricStalkStructureMap_map_maximalIdeal δ
  have hrinj : Function.Injective r := fun _ _ h =>
    hRV ((RingHom.congr_fun hcomp _).symm.trans
      ((congrArg i h).trans (RingHom.congr_fun hcomp _)))
  let : Algebra R S := r.toAlgebra
  let : Algebra S V := i.toAlgebra
  let : IsLocalHom (algebraMap S V) := hi
  let : IsScalarTower R S V := IsScalarTower.of_algebraMap_eq' hcomp.symm
  let iΩ := (algebraMap V Ω).comp i
  let : Algebra S Ω := iΩ.toAlgebra
  let : IsScalarTower S V Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R S Ω := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro a
    change algebraMap R Ω a = algebraMap V Ω (i (r a))
    exact (IsScalarTower.algebraMap_apply R V Ω a).trans
      (congrArg (algebraMap V Ω) (RingHom.congr_fun hcomp a).symm))
  have hiΩ : Function.Injective iΩ := (IsFractionRing.injective V Ω).comp hinj
  let : CharZero S := RingHom.charZero iΩ
  let E := FractionRing S
  let j : E →+* Ω := IsFractionRing.lift hiΩ
  let : Algebra E Ω := j.toAlgebra
  let : IsScalarTower S E Ω := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap hiΩ a).symm
  let : Algebra R E := ((algebraMap S E).comp r).toAlgebra
  have hRcomp : j.comp (algebraMap R E) = algebraMap R Ω := by
    apply RingHom.ext
    intro a
    change j (algebraMap S E (r a)) = algebraMap R Ω a
    rw [IsFractionRing.lift_algebraMap]
    exact (IsScalarTower.algebraMap_apply R S Ω a).symm
  have hRE : Function.Injective (algebraMap R E) := by
    intro a b hab
    apply hRΩ
    rw [← RingHom.congr_fun hRcomp a, ← RingHom.congr_fun hRcomp b]
    exact congrArg j hab
  let k : K →+* E := IsFractionRing.lift hRE
  let : Algebra K E := k.toAlgebra
  let : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq' (by
    apply IsFractionRing.ringHom_ext (A := R)
    intro a
    change algebraMap K Ω (algebraMap R K a) = j (k (algebraMap R K a))
    rw [IsFractionRing.lift_algebraMap]
    exact (IsScalarTower.algebraMap_apply R K Ω a).symm.trans (RingHom.congr_fun hRcomp a).symm)
  let : CharZero E := RingHom.charZero j
  let : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.extendScalars (algebraMap K E).injective
  let : IsAlgClosure E Ω := ⟨inferInstance, inferInstance⟩
  have hIE (τ : Ω ≃ₐ[E] Ω) : ∃ d : V.inertiaSubgroup K,
      ((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) = τ.restrictScalars K := by
    apply hI (τ.restrictScalars K)
    intro a
    change τ (algebraMap S Ω a) = algebraMap S Ω a
    rw [IsScalarTower.algebraMap_apply S E Ω]
    exact τ.commutes (algebraMap S E a)
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, E, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hrinj, hmax, hIE⟩

end EtaleFundamentalGroups.StrictHenselian
