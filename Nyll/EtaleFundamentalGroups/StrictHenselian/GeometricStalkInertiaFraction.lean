/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.StrictStalkValuationActionCompletion
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ResidueExactSequence
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # The original inertia and the exact geometric-stalk fraction field -/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

namespace EtaleFundamentalGroups.StrictHenselian

universe u v

/-- The geometric stalk is fixed by exactly the original valuation inertia. -/
theorem geometricStalk_fixed_iff_inertia
    (R : Type u) (K : Type v) (Ω : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (V : ValuationSubring Ω)
    [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω] [IsScalarTower R K Ω]
    [IsLocalHom (algebraMap R V)] :
    let _ : HenselianLocalRing V :=
      (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) Ω).toHenselianLocalRing
    let _ : IsAlgClosed (ResidueField V) :=
      IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) Ω
    let δ := (residue V).comp (algebraMap R V)
    let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
    let S := geometricStalk (Spec.map (CommRingCat.ofHom δ))
    let i := geometricStalkToHenselian (algebraMap R V)
    ∀ (σ : Ω ≃ₐ[K] Ω),
      (∀ a : S, σ (algebraMap V Ω (i a)) = algebraMap V Ω (i a)) ↔
      ∃ d : V.inertiaSubgroup K, ((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) = σ := by
  intro hHen hRes δ hδ S i σ
  refine ⟨geometricStalk_inertia_of_fixes R K Ω V σ, ?_⟩
  rintro ⟨d, rfl⟩
  let d' : decompositionGroup K V := d.val
  let τ := MulSemiringAction.toRingAut (decompositionGroup K V) V d'
  have hb : τ.toRingHom.comp (algebraMap R V) = algebraMap R V := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change d'.val (algebraMap V Ω (algebraMap R V a)) = algebraMap V Ω (algebraMap R V a)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K]
    exact d'.val.commutes (algebraMap R K a)
  have hres : (residue V).comp τ.toRingHom = residue V := by
    have hd : d' ∈ (decompositionGroupResidueAction K V).ker := by
      rw [decompositionGroupResidueAction_ker]
      exact d.property
    apply RingHom.ext
    intro a
    change residue V (d' • a) = residue V a
    rw [← decompositionGroupResidueAction_residue (K := K) V d' a]
    have hh : decompositionGroupResidueAction K V d' = 1 := hd
    rw [hh]
    rfl
  have hs := geometricStalkToHenselian_fixed_of_residue_fixed (algebraMap R V) τ hb hres
  intro a
  exact congrArg (algebraMap V Ω) (RingHom.congr_fun hs a)

/-- The original inertia group is the group of the algebraic closure over
the fraction field of the specified geometric stalk. The equivalence acts
by the original automorphisms on that very algebraic closure. -/
theorem exists_geometricStalk_inertiaFractionEquiv
    (R : Type u) (K : Type v) (Ω : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (V : ValuationSubring Ω)
    [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω] [IsScalarTower R K Ω]
    [IsLocalHom (algebraMap R V)] :
    let _ : HenselianLocalRing V :=
      (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) Ω).toHenselianLocalRing
    let _ : IsAlgClosed (ResidueField V) :=
      IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) Ω
    let δ := (residue V).comp (algebraMap R V)
    let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
    let S := geometricStalk (Spec.map (CommRingCat.ofHom δ))
    let i := geometricStalkToHenselian (algebraMap R V)
    let j := (algebraMap V Ω).comp i
    ∃ hJ : Function.Injective j,
      let M := FractionRing S
      let jM : M →+* Ω := IsFractionRing.lift hJ
      let _ : Algebra M Ω := jM.toAlgebra
      IsSepClosure M Ω ∧
        ∃ e : V.inertiaSubgroup K ≃* (Ω ≃ₐ[M] Ω), ∀ (s : V.inertiaSubgroup K) (z : Ω),
          e s z = ((s : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) z := by
  intro hHen hRes δ hδ S i j
  let φ := geometricStalkStructureMap δ
  have hφj : j.comp φ = algebraMap R Ω := by
    rw [RingHom.comp_assoc, geometricStalkToHenselian_comp_structure,
      ← IsScalarTower.algebraMap_eq R V Ω]
  have hRΩ : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  have hRV : Function.Injective (algebraMap R V) := by
    intro a b hab
    apply hRΩ
    rw [IsScalarTower.algebraMap_apply R V Ω,
      IsScalarTower.algebraMap_apply R V Ω, hab]
  have hJ : Function.Injective j := (IsFractionRing.injective V Ω).comp
    (geometricStalkToHenselian_injective (algebraMap R V) hRV)
  refine ⟨hJ, ?_⟩
  let M := FractionRing S
  let jM : M →+* Ω := IsFractionRing.lift hJ
  let _ : Algebra M Ω := jM.toAlgebra
  let f (s : V.inertiaSubgroup K) : Ω ≃ₐ[K] Ω := s.val.val
  have hz (a : S) : jM (algebraMap S M a) = j a :=
    IsFractionRing.lift_algebraMap (K := M) hJ a
  have hs (s : V.inertiaSubgroup K) : (f s).toRingHom.comp jM = jM := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro a
    change f s (jM (algebraMap S M a)) = jM (algebraMap S M a)
    rw [hz]
    exact (geometricStalk_fixed_iff_inertia R K Ω V (f s)).mpr ⟨s, rfl⟩ a
  let H : V.inertiaSubgroup K →* (Ω ≃ₐ[M] Ω) :=
    { toFun := fun s => AlgEquiv.ofCommutes (f s).toRingEquiv (RingHom.congr_fun (hs s))
      map_one' := by ext z; rfl
      map_mul' := by intro x y; ext z; rfl }
  have hKj : ∃ b : K →+* M, jM.comp b = algebraMap K Ω := by
    let a : R →+* M := (algebraMap S M).comp φ
    have ha : jM.comp a = algebraMap R Ω := by
      apply RingHom.ext
      intro x
      exact (hz (φ x)).trans (RingHom.congr_fun hφj x)
    have hinj : Function.Injective a := by
      intro x y he
      exact hRΩ (ha ▸ congrArg jM he)
    let b : K →+* M := IsFractionRing.lift hinj
    refine ⟨b, ?_⟩
    apply IsFractionRing.ringHom_ext (A := R)
    intro x
    change jM (b (algebraMap R K x)) = algebraMap K Ω (algebraMap R K x)
    rw [IsFractionRing.lift_algebraMap (K := K) hinj]
    exact (RingHom.congr_fun ha x).trans (IsScalarTower.algebraMap_apply R K Ω x)
  obtain ⟨b, hb⟩ := hKj
  let _ : Algebra K M := b.toAlgebra
  let _ : IsScalarTower K M Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (RingHom.congr_fun hb a).symm
  let _ : Algebra.IsAlgebraic M Ω := Algebra.IsAlgebraic.extendScalars b.injective
  let _ : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let _ : CharZero M := charZero_of_injective_ringHom b.injective
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  have hH : Function.Bijective H := by
    constructor
    · intro a b he
      apply Subtype.ext
      apply Subtype.ext
      apply AlgEquiv.ext
      intro z
      exact DFunLike.congr_fun he z
    · intro τ
      let τ' : Ω ≃ₐ[K] Ω :=
        AlgEquiv.ofCommutes τ.toRingEquiv
          fun z =>
            (congrArg τ (RingHom.congr_fun hb z).symm).trans
              ((τ.commutes (b z)).trans (RingHom.congr_fun hb z))
      have hfix (a : S) : τ' (j a) = j a := by
        rw [← hz a]
        exact τ.commutes (algebraMap S M a)
      obtain ⟨d, hd⟩ := (geometricStalk_fixed_iff_inertia R K Ω V τ').mp hfix
      refine ⟨d, ?_⟩
      apply AlgEquiv.ext
      intro z
      exact DFunLike.congr_fun hd z
  exact ⟨MulEquiv.ofBijective H hH, fun _ _ => rfl⟩

end EtaleFundamentalGroups.StrictHenselian
