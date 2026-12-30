/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.SchemeTheory.AbhyankarLemma.Geometry.Inertia.IdealLocalization
public import Nyll.SchemeTheory.AbhyankarLemma.Geometry.Residue.Tame
public import Nyll.AlgebraicCurves.Places.Ramification.GaloisBoundaryOrbits
public import Mathlib.Algebra.CharP.Invertible

/-! # Tame stabilizers of places in a Galois cover -/

@[expose] public section

noncomputable section

open AlgebraicCurve


namespace AlgebraicCurve.Place

open IsDedekindDomain

attribute [local instance] Place.instIsPrimeCenter Place.instIsFractionRingIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Ideal.Quotient.field

/-- The index along a model map is the original field index once both
inclusions are identified as the same ring homomorphism. -/
theorem ramificationIndexAlong_eq_of_toRingHom_eq_algebraMap
    {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L]
    (φ : F →ₐ[k] L) (hφ : φ.toRingHom = algebraMap F L) (x : Place k L) :
    Place.ramificationIndexAlong φ x = x.ramificationIndex F := by
  have halg : algebraAlong φ = ‹Algebra F L› :=
    Algebra.algebra_ext _ _ (DFunLike.congr_fun hφ)
  let index (alg : Algebra F L) : ℕ :=
    letI : Algebra F L := alg
    x.ramificationIndex F
  exact congrArg index halg

universe u

/-- The actual stabilizer over an algebraically closed constant field is
cyclic when the original ramification index is invertible. -/
theorem galoisPlacePreimage_stabilizer_isCyclic_of_isUnit_ramificationIndex
    {k F L : Type u} [Field k] [IsAlgClosed k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [IsCurveOver k F] [FiniteDimensional F L] [_root_.IsGalois F L]
    (S : Set (Place k F)) (x : Place.galoisPlacePreimage (L := L) S)
    (hx : IsUnit ((x.val.ramificationIndex F : ℕ) : k)) :
    IsCyclic (MulAction.stabilizer Gal(L/F) x) := by
  let v := x.val.restrict F
  let w : Place.galoisPlaceFiber (L := L) v := ⟨x.val, rfl⟩
  have hstab : MulAction.stabilizer Gal(L/F) w = MulAction.stabilizer Gal(L/F) x := by
    ext σ
    change σ • w = w ↔ σ • x = x
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun a : Place.galoisPlaceFiber (L := L) v => a.val) h
    · intro h
      apply Subtype.ext
      exact congrArg (fun a : Place.galoisPlacePreimage (L := L) S => a.val) h
  let A := v.toValuationSubring
  let B := Place.integralClosureAt L v
  let P := (Place.fiberCenter L v w.property).asIdeal
  let p := IsLocalRing.maximalIdeal A
  let : P.IsMaximal :=
    (Place.fiberCenter L v w.property).isPrime.isMaximal
      (Place.fiberCenter L v w.property).ne_bot
  let : P.LiesOver p := Place.fiberCenter_liesOver w.property
  let : MulSemiringAction Gal(L/F) B := IsIntegralClosure.MulSemiringAction A F L B
  let : IsGaloisGroup Gal(L/F) A B := IsGaloisGroup.of_isFractionRing Gal(L/F) A B F L
  have hp : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  let : Module.Finite k v.ResidueField := IsCurveOver.finiteResidue v
  let : Algebra.IsIntegral k v.ResidueField := Algebra.IsIntegral.of_finite k _
  let e : k ≃+* v.ResidueField :=
    RingEquiv.ofBijective (algebraMap k v.ResidueField)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := v.ResidueField))
  let : IsAlgClosed (A ⧸ p) :=
    IsAlgClosed.of_ringEquiv k v.ResidueField e
  let : Module.Finite (A ⧸ p) (B ⧸ P) :=
    TameAbhyankar.SGA1.residueModule_finite_of_liesOver p P
  have hsep : Field.finInsepDegree (A ⧸ p) (B ⧸ P) = 1 :=
    (isSeparable_iff_finInsepDegree_eq_one (A ⧸ p) (B ⧸ P)).mp inferInstance
  have hcard : Nat.card (P.toAddSubgroup.inertia Gal(L/F)) = x.val.ramificationIndex F := by
    rw [TameAbhyankar.SGA1.inertia_card_eq_ramificationIdx_mul_finInsepDegree
      (G := Gal(L/F)) p hp P, hsep, mul_one]
    exact (Place.ramificationIndex_eq_ramificationIdx_fiberCenter v w.property).symm
  let f := (Ideal.Quotient.mk P).comp ((algebraMap A B).comp (algebraMap k A))
  have hcop : Nat.Coprime (Nat.card (P.toAddSubgroup.inertia Gal(L/F)))
      (ringExpChar (B ⧸ P)) := by
    rw [hcard]
    rcases CharP.exists' k with hzero | ⟨l, hl, hchar⟩
    · let : CharZero k := hzero
      let : CharZero (B ⧸ P) := charZero_of_injective_ringHom f.injective
      rw [ringExpChar.eq_one]
      exact Nat.coprime_one_right _
    · let : Fact l.Prime := hl
      let : CharP k l := hchar
      let : CharP (B ⧸ P) l := charP_of_injective_ringHom f.injective l
      have hl' : l.Prime := Fact.out
      have he : ringExpChar (B ⧸ P) = l :=
        ExpChar.eq (R := B ⧸ P) inferInstance (.prime hl')
      rw [he]
      exact (hl'.coprime_iff_not_dvd.mpr ((CharP.isUnit_natCast_iff (R := k) hl').mp hx)).symm
  rw [← hstab, Place.galoisPlaceFiber_stabilizer_eq_inertia]
  exact TameAbhyankar.SGA1.idealInertia_isCyclic_of_card_coprime_ringExpChar
    (A := A) (B := B) (P := P) (Place.fiberCenter L v w.property).ne_bot hcop

end AlgebraicCurve.Place
