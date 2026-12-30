/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.InertiaFactorizationBaseChange
public import Nyll.AbelianVarieties.Reduction.TateInertiaFunctionalCriterion
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkValuationInertia

/-! # The actual Tate comparison on torsion-free inertia coinvariants over a DVR -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open EtaleFundamentalGroups.StrictHenselian

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R K Ω : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
variable [Algebra R Ω] [IsScalarTower R K Ω]
variable (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [IsLocalHom (algebraMap R V)]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

/-- A p-adic functional invariant under the original inertia group descends
through the actual specialization, using the actual strict local extension. -/
theorem valuationInertiaFunctional_factors_of_dvr
    (hA : AbelianSchemePropertyBundle R f) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (F : TateModule p (G.AlgPoints hc Ω) →ₗ[ℤ_[p]] ℤ_[p])
    (hF : ∀ d : V.inertiaSubgroup K,
      F.comp (valuationInertiaTateRepresentation V G hc K p d) = F) :
    ∃ F' : TateModule p (G.AlgPoints hc (IsLocalRing.ResidueField V)) →ₗ[ℤ_[p]] ℤ_[p],
      F'.comp (valuationTateSpecialization V G hc p) = F := by
  obtain ⟨S, hDom, hDVR, _, _, r, i, hr, hi, hcomp, hinj, hI⟩ :=
    exists_strictStalk_inertia_realization R K Ω V
  let : IsDomain S := hDom
  let : IsDiscreteValuationRing S := hDVR
  let : IsLocalHom r := hr
  let : IsLocalHom i := hi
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
  let κ := IsLocalRing.ResidueField V
  let : Algebra S κ := ((IsLocalRing.residue V).comp i).toAlgebra
  let : IsScalarTower S V κ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R S κ := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro a
    change algebraMap R κ a = algebraMap V κ (i (r a))
    exact (IsScalarTower.algebraMap_apply R V κ a).trans
      (congrArg (algebraMap V κ) (RingHom.congr_fun hcomp a).symm))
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
  have hRΩ : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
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
  have hpS : (p : S) ∈ IsLocalRing.maximalIdeal S := by
    have h := map_nonunit r (p : R) hp
    rwa [map_natCast] at h
  have hIE (τ : Ω ≃ₐ[E] Ω) : ∃ d : V.inertiaSubgroup K,
      ((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) = τ.restrictScalars K := by
    apply hI (τ.restrictScalars K)
    intro a
    change τ (algebraMap S Ω a) = algebraMap S Ω a
    rw [IsScalarTower.algebraMap_apply S E Ω]
    exact τ.commutes (algebraMap S E a)
  exact valuationInertiaFunctional_factors_of_baseChange (S := S) (E := E) V G hc p
    hA hpS hIE F hF

/-- Specialization on the original torsion-free inertia coinvariants of the
abelian scheme is an isomorphism at the residue characteristic. -/
theorem valuationInertiaTorsionFreeSpecialization_bijective_of_dvr
    (hA : AbelianSchemePropertyBundle R f) (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) :
    Function.Bijective (valuationInertiaTorsionFreeSpecialization V G hc K p) :=
  valuationInertiaTorsionFreeSpecialization_bijective_of_invariantDualFactorization V G hc K p hA
    (fun F hF ↦ valuationInertiaFunctional_factors_of_dvr V G hc p hA hp F hF)

end GoodReductionJacobian.RelativeGroupLaw
