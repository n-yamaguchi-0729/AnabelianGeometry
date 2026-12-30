/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselianEmbedding
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkDVR
public import Nyll.ValuedFieldTheory.Valuation.Henselian.RingEquiv
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.SepClosedResidueInertia
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.BaseChange
public import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-! # Valuation inertia from the geometric stalk of a discrete valuation ring -/

public section

open AlgebraicGeometry CategoryTheory RamificationTheory.HilbertRamification.ValuationSubring

namespace EtaleFundamentalGroups.StrictHenselian

universe u v

/-- An original automorphism fixing the specified geometric stalk belongs
to the inertia of the chosen valuation. -/
theorem geometricStalk_inertia_of_fixes
    (R : Type u) (K : Type v) (Ω : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (V : _root_.ValuationSubring Ω)
    [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω] [IsScalarTower R K Ω]
    [IsLocalHom (algebraMap R V)] :
    let _ : HenselianLocalRing V :=
      (strictlyHenselianLocalRing_of_isIntegrallyClosed (↥V) Ω).toHenselianLocalRing
    let _ : IsAlgClosed (IsLocalRing.ResidueField V) :=
      IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥V) Ω
    let δ := (IsLocalRing.residue V).comp (algebraMap R V)
    let _ : IsLocalHom δ := RingHom.isLocalHom_comp _ _
    let S := geometricStalk (Spec.map (CommRingCat.ofHom δ))
    let i := geometricStalkToHenselian (algebraMap R V)
    ∀ (σ : Ω ≃ₐ[K] Ω),
      (∀ a : S, σ (algebraMap V Ω (i a)) = algebraMap V Ω (i a)) →
      ∃ d : V.inertiaSubgroup K, ((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) = σ := by
  intro hHen hRes δ hδ S i σ hσ
  have hRΩ : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  have hRV : Function.Injective (algebraMap R V) := by
    intro a b hab
    apply hRΩ
    rw [IsScalarTower.algebraMap_apply R V Ω,
      IsScalarTower.algebraMap_apply R V Ω, hab]
  let r : R →+* S := geometricStalkStructureMap δ
  let _ : IsDiscreteValuationRing S := geometricStalk_isDiscreteValuationRing δ
  have hr : IsLocalHom r := geometricStalkStructureMap_isLocalHom δ
  have hi : IsLocalHom i := geometricStalkToHenselian_isLocalHom (algebraMap R V)
  have hcomp : i.comp r = algebraMap R V :=
    geometricStalkToHenselian_comp_structure (algebraMap R V)
  have hinj : Function.Injective i :=
    geometricStalkToHenselian_injective (algebraMap R V) hRV
  let : Algebra R S := r.toAlgebra
  let iΩ : S →+* Ω := (algebraMap V Ω).comp i
  have hiΩ : Function.Injective iΩ :=
    (IsFractionRing.injective V Ω).comp hinj
  let : Algebra S Ω := iΩ.toAlgebra
  have : IsScalarTower R S Ω := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro a
    change algebraMap R Ω a = algebraMap V Ω (i (r a))
    rw [IsScalarTower.algebraMap_apply R V Ω]
    exact congrArg (algebraMap V Ω) (RingHom.congr_fun hcomp a).symm)
  let E := FractionRing S
  let j : E →+* Ω := IsFractionRing.lift hiΩ
  let : Algebra E Ω := j.toAlgebra
  have : IsScalarTower S E Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hiΩ a).symm
  have hRE : Function.Injective (algebraMap R E) := by
    intro a b hab
    apply hRΩ
    rw [IsScalarTower.algebraMap_apply R S Ω,
      IsScalarTower.algebraMap_apply R S Ω]
    apply congrArg iΩ
    apply IsFractionRing.injective S E
    exact hab
  have : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R S E]
    change algebraMap R Ω a = j (algebraMap S E (r a))
    rw [IsFractionRing.lift_algebraMap]
    exact IsScalarTower.algebraMap_apply R S Ω a)
  have : CharZero E := charZero_of_injective_algebraMap hRE
  have : Algebra.IsAlgebraic R Ω :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := Ω)).mpr inferInstance
  have : Algebra.IsAlgebraic E Ω := Algebra.IsAlgebraic.extendScalars hRE
  have : IsAlgClosure E Ω := ⟨inferInstance, inferInstance⟩
  let W : _root_.ValuationSubring E := V.comap j
  let f : S →+* W := (algebraMap S E).codRestrict W.toSubring (by
    intro a
    change j (algebraMap S E a) ∈ V
    rw [IsFractionRing.lift_algebraMap]
    exact (i a).property)
  let q : W →+* V := (j.comp W.subtype).codRestrict V.toSubring (fun a => a.property)
  have hqf : q.comp f = i := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact IsFractionRing.lift_algebraMap hiΩ a
  have : IsLocalHom (q.comp f) := by
    rw [hqf]
    exact hi
  have : IsLocalHom f := isLocalHom_of_comp f q
  have hfrange := bijective_rangeRestrict_comp_of_valuationRing f W.subtype rfl
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply IsFractionRing.injective S E
      exact congrArg (fun z : W => (z : E)) hab
    · intro z
      obtain ⟨a, ha⟩ := hfrange.surjective (W.subtype.rangeRestrict z)
      refine ⟨a, ?_⟩
      apply Subtype.ext
      exact congrArg (fun y : W.subtype.range => (y : E)) ha
  let e : S ≃+* W := RingEquiv.ofBijective f hf
  have hWHenselian : HenselianRing W (IsLocalRing.maximalIdeal W) :=
    ValuationTheory.Henselian.henselianRing_maximalIdeal_of_ringEquiv e
  have hWSep : IsSepClosed (IsLocalRing.ResidueField W) := by
    let eRes := IsLocalRing.ResidueField.mapEquiv e
    constructor
    intro p hp
    have hsplit := IsSepClosed.splits_of_separable (p.map eRes.symm.toRingHom)
      (hp.map (f := eRes.symm.toRingHom))
    simpa only [Polynomial.map_map, RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm, Polynomial.map_id] using hsplit.map eRes.toRingHom
  have : W.valuation.HasExtension V.valuation := by
    apply _root_.Valuation.HasExtension.ofComapInteger
    ext a
    change V.valuation (j a) ≤ 1 ↔ W.valuation a ≤ 1
    rw [_root_.ValuationSubring.valuation_le_one_iff,
      _root_.ValuationSubring.valuation_le_one_iff]
    rfl
  have : HenselianRing W.valuation.valuationSubring
      (IsLocalRing.maximalIdeal W.valuation.valuationSubring) := by
    rw [_root_.ValuationSubring.valuationSubring_valuation]
    exact hWHenselian
  have : IsSepClosed (IsLocalRing.ResidueField W.valuation.valuationSubring) := by
    rw [_root_.ValuationSubring.valuationSubring_valuation]
    exact hWSep
  have hσj : σ.toRingHom.comp j = j := by
    apply IsFractionRing.ringHom_ext (A := S)
    intro a
    change σ (j (algebraMap S E a)) = j (algebraMap S E a)
    rw [IsFractionRing.lift_algebraMap]
    exact hσ a
  let τ : Ω ≃ₐ[E] Ω :=
    AlgEquiv.ofCommutes σ.toRingEquiv (RingHom.congr_fun hσj)
  have hτ : ∃ d : inertiaGroup E V.valuation.valuationSubring,
      ((d : decompositionGroup E V.valuation.valuationSubring) : Ω ≃ₐ[E] Ω) = τ :=
    ⟨henselianGalToInertia W.valuation V.valuation τ, rfl⟩
  rw [_root_.ValuationSubring.valuationSubring_valuation] at hτ
  obtain ⟨d, hd⟩ := hτ
  let dK : V.decompositionSubgroup K := ⟨σ, by
    have hm := (d : V.decompositionSubgroup E).property
    rw [hd] at hm
    exact hm⟩
  have hdK : dK ∈ V.inertiaSubgroup K := by
    apply (HilbertRamification.ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits V dK).mpr
    intro a
    have ha := (HilbertRamification.ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits V
      (d : V.decompositionSubgroup E)).mp d.property a
    rw [hd] at ha
    exact ha
  exact ⟨⟨dK, hdK⟩, rfl⟩

/-- The actual geometric stalk inside the selected valuation ring is a
strictly Henselian DVR. Every original field automorphism fixing this stalk
is an element of the original inertia subgroup. The stalk, its embedding,
and inertia membership are constructed from the original local map. -/
theorem exists_strictStalk_inertia_realization
    (R : Type u) (K : Type v) (Ω : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (V : _root_.ValuationSubring Ω)
    [Algebra R V] [Algebra R Ω] [IsScalarTower R V Ω] [IsScalarTower R K Ω]
    [IsLocalHom (algebraMap R V)] :
    ∃ (S : CommRingCat.{u}) (_ : IsDomain S)
      (_ : IsDiscreteValuationRing S) (_ : HenselianLocalRing S)
      (_ : IsSepClosed (IsLocalRing.ResidueField S))
      (r : R →+* S) (i : S →+* V),
      IsLocalHom r ∧ IsLocalHom i ∧ i.comp r = algebraMap R V ∧
      Function.Injective i ∧
      ∀ (σ : Ω ≃ₐ[K] Ω),
        (∀ a : S, σ (algebraMap V Ω (i a)) = algebraMap V Ω (i a)) →
        ∃ d : V.inertiaSubgroup K,
          ((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) = σ := by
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
  have : HenselianLocalRing S := inferInstance
  have : IsSepClosed (IsLocalRing.ResidueField S) := inferInstance
  let r : R →+* S := geometricStalkStructureMap δ
  let i : S →+* V := geometricStalkToHenselian (algebraMap R V)
  have hr : IsLocalHom r := geometricStalkStructureMap_isLocalHom δ
  have hi : IsLocalHom i := geometricStalkToHenselian_isLocalHom (algebraMap R V)
  have hcomp : i.comp r = algebraMap R V :=
    geometricStalkToHenselian_comp_structure (algebraMap R V)
  have hinj : Function.Injective i :=
    geometricStalkToHenselian_injective (algebraMap R V) hRV
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, r, i, hr, hi, hcomp,
    hinj, geometricStalk_inertia_of_fixes R K Ω V⟩

end EtaleFundamentalGroups.StrictHenselian
