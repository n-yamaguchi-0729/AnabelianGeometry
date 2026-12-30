/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.PicardGroup

import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
import Mathlib.Algebra.Ring.Subsemiring.Basic

/-!
# Residue fields after adjoining constants

Every residue lifts to an element in a finite simple layer. Surjectivity of
reduction from its normalization lets us replace that lift by an integral
element. Its reduction lies in the compositum because the discriminant of
the constant power basis is a unit at every place.
-/

public section

namespace AlgebraicCurves.Places.Proofs.PlaceResidueFieldCompositum

open _root_.AlgebraicCurve _root_.AlgebraicCurve.Place IntermediateField

namespace AlgebraicCurve.Place.ResidueCompositumAux

section Constants
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mem_of_isIntegral (w : Place K F) {y : F} (hy : IsIntegral K y) : y ∈ w.toValuationSubring
  := by
  exact w.mem_toValuationSubring_of_isIntegral hy.tower_top

theorem isUnit_of_isIntegral (w : Place K F) {y : F} (hy : IsIntegral K y) (hy0 : y ≠ 0) :
    IsUnit (⟨y, mem_of_isIntegral w hy⟩ : w.toValuationSubring) := by
  exact IsUnit.of_mul_eq_one (⟨y⁻¹, mem_of_isIntegral w hy.inv⟩ : w.toValuationSubring)
    (Subtype.ext (mul_inv_cancel₀ hy0))

end Constants

section Layer

variable {K F F₁ : Type*} [Field K] [Field F] [Field F₁]
  [Algebra K F] [Algebra K F₁] [Algebra F F₁] [IsScalarTower K F F₁]
  [FiniteDimensional F F₁] [Algebra.IsSeparable F F₁]

private theorem integralPowerBasis (v : Place K F) (B : PowerBasis F F₁)
    (constant : IsIntegral K B.gen) {z : F₁} (hz : IsIntegral v.toValuationSubring z) :
    z ∈ Algebra.adjoin v.toValuationSubring ({B.gen} : Set F₁) := by
  have : IsScalarTower v.toValuationSubring F F₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K v.toValuationSubring F₁ :=
    IsScalarTower.of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply K F F₁ a
  let d := Algebra.discr F B.basis
  have integral : IsIntegral K d := by
    apply Algebra.discr_isIntegral F
    intro i
    rw [PowerBasis.coe_basis]
    exact constant.pow _
  have nz : d ≠ 0 := (Algebra.discr_isUnit_of_basis F B.basis).ne_zero
  let R := Algebra.adjoin v.toValuationSubring ({B.gen} : Set F₁)
  have scaled : d • z ∈ R :=
    Algebra.discr_mul_isIntegral_mem_adjoin F (B := B) constant.tower_top hz
  have inverse : algebraMap F F₁ d⁻¹ ∈ R :=
    R.algebraMap_mem (⟨d⁻¹, mem_of_isIntegral v integral.inv⟩ : v.toValuationSubring)
  have recover := R.mul_mem inverse scaled
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ nz, map_one, one_mul] at recover
  exact recover

theorem mem_adjoin_of_isIntegral_valuationSubring (v : Place K F) {α : F₁} (hαK : IsIntegral K α)
    (hgen : IntermediateField.adjoin F ({α} : Set F₁) = ⊤) {z : F₁}
    (hz : IsIntegral v.toValuationSubring z) :
    z ∈ Algebra.adjoin v.toValuationSubring ({α} : Set F₁) := by
  let e := (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let B := (IntermediateField.adjoin.powerBasis (show IsIntegral F α from hαK.tower_top)).map e
  have eq : B.gen = α := by
    change e (IntermediateField.adjoin.powerBasis (show IsIntegral F α from hαK.tower_top)).gen = α
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  rw [← eq]
  exact integralPowerBasis v B (by rw [eq]; exact hαK) hz

end Layer

section LayerThrough

theorem algebraMap_mem_adjoin_of_mem_adjoin {K K' F F' : Type*} [Field K] [Field K'] [Field F]
  [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F'] {α s : K'}
    (hs : s ∈ Algebra.adjoin K ({α} : Set K')) :
    algebraMap K' F' s ∈ IntermediateField.adjoin F ({algebraMap K' F' α} : Set F') := by
  let E := IntermediateField.adjoin F ({algebraMap K' F' α} : Set F')
  let pre := (E.toSubalgebra.restrictScalars K).comap (IsScalarTower.toAlgHom K K' F')
  have incl : Algebra.adjoin K ({α} : Set K') ≤ pre :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self F _))
  exact incl hs

theorem isIntegral_algebraMap_of_isIntegral {K K' F F' : Type*} [Field K] [Field K'] [Field F]
  [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F'] {α : K'} (hα : IsIntegral K α) :
    IsIntegral F (algebraMap K' F' α) := by
  exact (hα.map (IsScalarTower.toAlgHom K K' F')).tower_top

theorem isSeparable_algebraMap_of_isSeparable {K K' F F' : Type*} [Field K] [Field K'] [Field F]
  [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F'] {α : K'} (hα : IsSeparable K α) :
    IsSeparable F (algebraMap K' F' α) := by
  refine IsSeparable.tower_top F (show IsSeparable K (algebraMap K' F' α) from ?_)
  unfold IsSeparable
  rw [minpoly.algebraMap_eq (algebraMap K' F').injective]
  exact hα

theorem finiteConstantSupport {K' F F' : Type*} [Field K'] [Field F] [Field F']
    [Algebra K' F'] [Algebra F F'] {t : F'} (ht : t ∈ Algebra.adjoin F (Set.range (algebraMap K'
  F'))) :
    ∃ S : Finset K', t ∈ Algebra.adjoin F ((algebraMap K' F') '' (S : Set K')) := by
  classical
  let A (s : Finset K') := Algebra.adjoin F ((algebraMap K' F') '' (s : Set K'))
  have mono : Monotone (fun s => (A s).toSubsemiring) := by
    intro s u le
    exact Algebra.adjoin_mono (Set.image_mono (show (s : Set K') ⊆ u from le))
  have outside : Algebra.adjoin F (Set.range (algebraMap K' F')) ≤ ⨆ s, A s := by
    apply Algebra.adjoin_le
    rintro _ ⟨c, rfl⟩
    apply Algebra.mem_iSup_of_mem ({c} : Finset K')
    exact Algebra.subset_adjoin ⟨c, Finset.mem_singleton_self c, rfl⟩
  have mem : t ∈ (iSup A).toSubsemiring := outside ht
  rw [Algebra.iSup_toSubsemiring] at mem
  exact (Subsemiring.mem_iSup_of_directed mono.directed_le).mp mem

theorem exists_layer {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) (x : F') :
    ∃ α : K', x ∈ IntermediateField.adjoin F ({algebraMap K' F' α} : Set F') := by
  classical
  have generated : x ∈ Algebra.adjoin F (Set.range (algebraMap K' F')) := by
    rw [hgen]
    exact Algebra.mem_top
  obtain ⟨s, support⟩ := finiteConstantSupport generated
  let E := IntermediateField.adjoin K (s : Set K')
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic
      (R := K) a).isIntegral
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E K'
  obtain ⟨a, gen⟩ := Field.exists_primitive_element K E
  have recover : K⟮(a : K')⟯ = E := by
    rw [← IntermediateField.lift_adjoin_simple K E a, gen, IntermediateField.lift_top]
  refine ⟨a, ?_⟩
  let L := F⟮algebraMap K' F' (a : K')⟯
  have incl : Algebra.adjoin F ((algebraMap K' F') '' (s : Set K')) ≤ L.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨b, hb, rfl⟩
    change algebraMap K' F' b ∈ L
    apply algebraMap_mem_adjoin_of_mem_adjoin (K := K)
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) (a : K')), recover]
    exact IntermediateField.subset_adjoin K _ hb
  exact incl support

end LayerThrough

section Inside

variable {F F' : Type*} [Field F] [Field F'] [Algebra F F']

theorem adjoin_gen_eq_top (a : F') :
    IntermediateField.adjoin F
        ({(⟨a, IntermediateField.mem_adjoin_simple_self F a⟩ : IntermediateField.adjoin F ({a} :
          Set F'))} :
          Set (IntermediateField.adjoin F ({a} : Set F'))) = ⊤ := by
  apply IntermediateField.lift_injective
  exact (IntermediateField.lift_adjoin_simple F F⟮a⟯
    ⟨a, IntermediateField.mem_adjoin_simple_self F a⟩).trans
      (IntermediateField.lift_top F F⟮a⟯).symm

theorem isSeparable_adjoin_simple {a : F'} (ha : IsSeparable F a) :
    Algebra.IsSeparable F (IntermediateField.adjoin F ({a} : Set F')) :=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F F').mpr ha

theorem isIntegral_gen_of_isIntegral {K : Type*} [Field K] [Algebra K F] [Algebra K F']
  [IsScalarTower K F F']
    {a : F'} (ha : IsIntegral K a) :
    IsIntegral K (⟨a, IntermediateField.mem_adjoin_simple_self F a⟩ : IntermediateField.adjoin F
      ({a} : Set F')) := by
  let E := F⟮a⟯
  have : IsScalarTower K E F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (isIntegral_algHom_iff (E.val.restrictScalars K) Subtype.val_injective).mp ha

end Inside

section ResidueChase

open IsLocalRing

theorem residue_mem_adjoin_of_mem_adjoin {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field
  F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral K K']
      [Algebra.IsIntegral F F']
    (W : Place K' F') (F₁ : IntermediateField F F') (α : K') (hα : algebraMap K' F' α ∈ F₁)
    (z : F₁)
    (hz : z ∈ Algebra.adjoin ((W.forgetConstants (K := K)).restrict F).toValuationSubring
      ({⟨algebraMap K' F' α, hα⟩} : Set F₁)) :
    ∃ hzO : ((z : F₁) : F') ∈ W.toValuationSubring,
      IsLocalRing.residue W.toValuationSubring ⟨(z : F'), hzO⟩ ∈
        IntermediateField.adjoin K' (E := W.ResidueField)
          (Set.range ((W.forgetConstants (K := K)).restrictResidueMap (F := F))) := by
  let w := W.forgetConstants (K := K)
  let A := IntermediateField.adjoin K' (E := W.ResidueField)
    (Set.range (w.restrictResidueMap (F := F)))
  let reduced := A.toSubfield.toSubring.comap (residue W.toValuationSubring)
  let good := reduced.map W.toValuationSubring.subtype
  let B : Subalgebra (w.restrict F).toValuationSubring F₁ :=
    { (good.comap F₁.val.toRingHom).toSubsemiring with
      algebraMap_mem' := fun r => by
        refine ⟨w.restrictInclusion (F := F) r, ?_, rfl⟩
        exact IntermediateField.subset_adjoin K' _
          ⟨residue _ r, w.restrictResidueMap_residue (F := F) r⟩ }
  have incl : Algebra.adjoin (w.restrict F).toValuationSubring
      ({⟨algebraMap K' F' α, hα⟩} : Set F₁) ≤ B := by
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    exact ⟨algebraMap K' W.toValuationSubring α, A.algebraMap_mem α, rfl⟩
  obtain ⟨u, hu, eq⟩ := (show (z : F') ∈ good from incl hz)
  have mem : (z : F') ∈ W.toValuationSubring := by
    rw [← eq]
    exact u.property
  refine ⟨mem, ?_⟩
  have id : (⟨(z : F'), mem⟩ : W.toValuationSubring) = u := Subtype.ext eq.symm
  rw [id]
  exact hu

end ResidueChase

section Tower

variable {K F F₁ F' : Type*} [Field K] [Field F] [Field F₁] [Field F']
  [Algebra K F] [Algebra K F₁] [Algebra K F'] [Algebra F F₁] [Algebra F₁ F'] [Algebra F F']
  [IsScalarTower F F₁ F'] [IsScalarTower K F F'] [IsScalarTower K F₁ F'] [IsScalarTower K F F₁]
  [Algebra.IsIntegral F F'] [Algebra.IsIntegral F₁ F'] [Algebra.IsIntegral F F₁]

theorem restrict_restrict (w : Place K F') : (w.restrict F₁).restrict F = w.restrict F := by
  apply Place.ext
  rw [restrict_toValuationSubring, restrict_toValuationSubring, restrict_toValuationSubring,
    ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq F F₁ F']

end Tower

section Main

open _root_.AlgebraicCurve.Place.FiberCenterResidueComparison

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']

theorem main (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤) (W : Place K' F') :
    IntermediateField.adjoin K' (E := W.ResidueField)
        (Set.range ((W.forgetConstants (K := K)).restrictResidueMap (F := F))) = ⊤ := by
  have : Algebra.IsIntegral K K' := Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
  let w := W.forgetConstants (K := K)
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, inside⟩ := exists_layer (K := K) hgen (x : F')
  let c := algebraMap K' F' a
  let L := F⟮c⟯
  have sep : IsSeparable K a := Algebra.IsSeparable.isSeparable K a
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional
    (isIntegral_algebraMap_of_isIntegral (F := F) (F' := F') sep.isIntegral)
  have : Algebra.IsSeparable F L :=
    isSeparable_adjoin_simple (isSeparable_algebraMap_of_isSeparable (F := F) (F' := F') sep)
  have : IsScalarTower K L F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral L F' := Algebra.IsIntegral.tower_top (R := F)
  have over : (w.restrict L).restrict F = w.restrict F := restrict_restrict (F := F) (F₁ := ↥L) w
  let localX : (w.restrict L).toValuationSubring := ⟨⟨_, inside⟩, x.property⟩
  obtain ⟨d, eq⟩ := surjective_residueOfCenter over (IsLocalRing.residue _ localX)
  have constant : IsIntegral K c := sep.isIntegral.map (IsScalarTower.toAlgHom K K' F')
  have polynomial := mem_adjoin_of_isIntegral_valuationSubring (w.restrict F)
    (isIntegral_gen_of_isIntegral (F := F) constant) (adjoin_gen_eq_top c) d.property
  obtain ⟨hd, reduced⟩ := residue_mem_adjoin_of_mem_adjoin (K := K) W L a
    (IntermediateField.mem_adjoin_simple_self F c) d.val polynomial
  have lift := congrArg (w.restrictResidueMap (F := L)) eq
  rw [residueOfCenter_apply, restrictResidueMap_residue, restrictResidueMap_residue] at lift
  change IsLocalRing.residue W.toValuationSubring ⟨((d : L) : F'), hd⟩ =
    IsLocalRing.residue W.toValuationSubring x at lift
  rw [← lift]
  exact reduced

end Main

end AlgebraicCurve.Place.ResidueCompositumAux

open _root_.AlgebraicCurve
  _root_.AlgebraicCurves.Places.Proofs.PlaceResidueFieldCompositum.AlgebraicCurve in
theorem _root_.AlgebraicCurve.Place.residueField_eq_compositum_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (W : Place K' F') :
    IntermediateField.adjoin K' (E := W.ResidueField)
        (Set.range ((W.forgetConstants (K := K)).restrictResidueMap (F := F))) = ⊤ :=
  AlgebraicCurve.Place.ResidueCompositumAux.main hgen W
end AlgebraicCurves.Places.Proofs.PlaceResidueFieldCompositum

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
