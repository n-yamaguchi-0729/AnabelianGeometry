/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Nyll.AbelianVarieties.Tate.Representation
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPoints
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFormallyUnramifiedSchemeNsmulIsUnit
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.LocalSchemeSections
public import Nyll.ValuedFieldTheory.Ramification.InertiaSubgroup
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Nyll.AbelianVarieties.Reduction.ValuationSpecialization
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.TowerPointComparison

/-! # Inertia on torsion of a proper group scheme

Specialization is constant on inertia orbits and injective on torsion of
invertible order. Compare points on the generic fibre using the additive
equivalence for scalar towers before passing to the Tate representation.
-/

@[expose] public section

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

private theorem inertia_fixes_point
    {R : Type u} [CommRing R] [IsLocalRing R]
    (K : Type u) [Field K] [Algebra R K]
    {Ω : Type u} [Field Ω] [Algebra R Ω] [Algebra K Ω] [IsScalarTower R K Ω]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (n : ℕ) (hn : IsUnit (n : R))
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap R Ω r ∈ A)
    (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ A.inertiaSubgroupIn K)
    (x : L.AlgPoints hc Ω) (hx : n • x = 0) :
    AlgPoints.map (σ.restrictScalars R).toAlgHom x = x := by
  let i : R →+* A := (algebraMap R Ω).codRestrict A.toSubring hA
  let : Algebra R A := i.toAlgebra
  have : IsScalarTower R A Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra R (IsLocalRing.ResidueField A) := ((IsLocalRing.residue A).comp i).toAlgebra
  have : IsScalarTower R A (IsLocalRing.ResidueField A) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨d, hd, rfl⟩ := (A.mem_inertiaSubgroupIn_iff K).mp hσ
  refine valuationSpecialization_eq_of_nsmul_eq_zero A L hc n hn _ x ?_ hx
    (valuationSpecialization_inertia A L hc K d hd x)
  rw [← map_nsmul, hx, map_zero]

theorem specMap_comp_eq_self_of_mem_inertiaSubgroupIn_of_isTorsionPoint
    {R : Type u} [CommRing R] [IsLocalRing R]
    (K : Type u) [Field K] [Algebra R K]
    {Ω : Type u} [Field Ω] [Algebra R Ω] [Algebra K Ω] [IsScalarTower R K Ω]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f] (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R))
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap R Ω r ∈ A)
    (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ A.inertiaSubgroupIn K)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) f)
    (hx : L.IsTorsionPoint (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) n x) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x.val = x.val :=
  by
    have hc : L.IsCommutative := fun t a b => hcomm t a b
    let y : L.AlgPoints hc Ω := AlgPoints.ofPoint x
    have fixed := inertia_fixes_point K L hc n hn A hA σ hσ y
      ((AlgPoints.nsmul_eq_zero_iff n y).mpr hx)
    exact congrArg (fun a : L.AlgPoints hc Ω => (AlgPoints.toPoint a).val) fixed

/-- For a proper commutative group scheme over a local ring, inertia acts trivially on the
prime-power Tate module of the actual generic-fibre point group whenever the prime is a unit
in the base ring. The finite-level fixedness is supplied by the geometric inertia theorem;
no Tate rank or torsion fixedness is assumed. This is the algebraic action, without a claim
of continuity or of the reverse good-reduction criterion. -/
theorem inertiaSubgroupIn_le_primePowerTateKer
    {R : Type u} [CommRing R] [IsLocalRing R]
    (K : Type u) [Field K] [Algebra R K]
    {Ω : Type u} [Field Ω] [Algebra R Ω] [Algebra K Ω] [IsScalarTower R K Ω]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : R))
    (A : ValuationSubring Ω) (hA : ∀ r : R, algebraMap R Ω r ∈ A) :
    A.inertiaSubgroupIn K ≤
      (TateModule.rep p
        ((L.genericFibre K).AlgPoints
          (IsCommutative.baseChange (specGenericFibreInclusion R K) hc) Ω)
        (Ω ≃ₐ[K] Ω)).ker := by
  intro σ hσ
  change TateModule.rep p _ _ σ = 1
  apply TateModule.rep_eq_one_of_forall_torsionBy
  intro n m hm
  let e := L.algPointsBaseChangeEquivOfTower (S := K) (T := Ω) hc
  apply e.injective
  rw [AlgPoints.smul_def]
  have ht := (AlgPoints.nsmul_eq_zero_iff (p ^ n) m).mpr
    ((AlgPoints.mem_torsionBy_iff (p ^ n) m).mp hm)
  have killed : (p ^ n) • e m = 0 :=
    (map_nsmul e (p ^ n) m).symm.trans ((congrArg e ht).trans e.map_zero)
  exact (L.algPointsBaseChangeEquivOfTower_map hc σ.toAlgHom m).trans
    (inertia_fixes_point K L hc (p ^ n) (by simpa only [Nat.cast_pow] using hp.pow n)
      A hA σ hσ (e m) killed)

end GoodReductionJacobian.RelativeGroupLaw
