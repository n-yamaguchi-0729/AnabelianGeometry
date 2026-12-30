/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime

/-!
# Residues at a normalization prime

Reduction factors through the quotient by the centre. A regular fraction reduces
to the quotient of its numerator and its denominator in that field.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain

namespace AlgebraicCurve.Place.FiberCenterResidueComparison

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

section ResidueDictionary

variable {v : Place K F} {w : Place K F'}

/-- Inclusion of the integral closure into the chosen local ring. -/
def toValuationSubringOfRestrictEq (hw : w.restrict F = v) :
    integralClosureAt F' v →+* w.toValuationSubring where
  toFun c := ⟨algebraMap (integralClosureAt F' v) F' c, forall_mem_of_restrict_eq hw c⟩
  map_one' := Subtype.ext (map_one (algebraMap (integralClosureAt F' v) F'))
  map_zero' := Subtype.ext (map_zero (algebraMap (integralClosureAt F' v) F'))
  map_add' x y := Subtype.ext (map_add (algebraMap (integralClosureAt F' v) F') x y)
  map_mul' x y := Subtype.ext (map_mul (algebraMap (integralClosureAt F' v) F') x y)

omit [FiniteDimensional F F'] in
@[scoped simp]
theorem coe_toValuationSubringOfRestrictEq (hw : w.restrict F = v)
    (c : integralClosureAt F' v) :
    (toValuationSubringOfRestrictEq hw c : F')
      = algebraMap (integralClosureAt F' v) F' c := rfl

/-- Reduction of integral elements at the chosen place. -/
def residueOfCenter (hw : w.restrict F = v) :
    integralClosureAt F' v →+* w.ResidueField :=
  (Ideal.Quotient.mk (IsLocalRing.maximalIdeal w.toValuationSubring)).comp
    (toValuationSubringOfRestrictEq hw)

omit [FiniteDimensional F F'] in
theorem residueOfCenter_apply (hw : w.restrict F = v) (c : integralClosureAt F' v) :
    residueOfCenter hw c = IsLocalRing.residue w.toValuationSubring
      (toValuationSubringOfRestrictEq hw c) := rfl

omit [FiniteDimensional F F'] in
theorem ker_residueOfCenter (hw : w.restrict F = v) :
    RingHom.ker (residueOfCenter hw) = (fiberCenter F' v hw).asIdeal := by
  ext c
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal w.toValuationSubring)
    (toValuationSubringOfRestrictEq hw c) = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The normalization prime quotient realizes the whole residue field. -/
def residueFieldEquivQuotientCenter (hw : w.restrict F = v) :
    integralClosureAt F' v ⧸ (fiberCenter F' v hw).asIdeal ≃+* w.ResidueField := by
  classical
  let Q := fiberCenter F' v hw
  let I := Q.asIdeal
  have : I.IsMaximal := Q.isPrime.isMaximal Q.ne_bot
  let : Field (integralClosureAt F' v ⧸ I) := Ideal.Quotient.field I
  have vanishes (a : integralClosureAt F' v) (ha : a ∈ I) : residueOfCenter hw a = 0 := by
    rw [← RingHom.mem_ker, ker_residueOfCenter]
    exact ha
  let f := Ideal.Quotient.lift I (residueOfCenter hw) vanishes
  refine RingEquiv.ofBijective f ⟨f.injective, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  have reg : (x : F') ∈ Q.valuationSubringAtPrime F' := by
    rw [← toValuationSubring_eq_of_restrict_eq hw]
    exact x.property
  obtain ⟨a, b, hb, cleared⟩ := reg
  have bn : b ≠ 0 := fun h => hb (h.symm ▸ Q.asIdeal.zero_mem)
  have nzb := (map_ne_zero_iff _ (IsFractionRing.injective (integralClosureAt F' v) F')).mpr bn
  have eq : x * toValuationSubringOfRestrictEq hw b = toValuationSubringOfRestrictEq hw a :=
    Subtype.ext ((congrArg (· * algebraMap (integralClosureAt F' v) F' b) cleared).trans
      (inv_mul_cancel_right₀ nzb _))
  have nz : f (Ideal.Quotient.mk I b) ≠ 0 :=
    (map_ne_zero_iff f f.injective).mpr (fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mp h))
  refine ⟨Ideal.Quotient.mk I a / Ideal.Quotient.mk I b, ?_⟩
  rw [map_div₀, div_eq_iff nz]
  exact (congrArg (IsLocalRing.residue w.toValuationSubring) eq.symm).trans
    (map_mul (IsLocalRing.residue w.toValuationSubring) x (toValuationSubringOfRestrictEq hw b))

theorem residueFieldEquivQuotientCenter_mk (hw : w.restrict F = v)
    (c : integralClosureAt F' v) :
    residueFieldEquivQuotientCenter hw (Ideal.Quotient.mk _ c) = residueOfCenter hw c := rfl

theorem surjective_residueOfCenter (hw : w.restrict F = v) :
    Function.Surjective (residueOfCenter hw) :=
  (residueFieldEquivQuotientCenter hw).surjective.comp Ideal.Quotient.mk_surjective

/-- Transport the valuation ring along equality of places. -/
def placeCongrEquiv {u u' : Place K F} (h : u = u') :
    u.toValuationSubring ≃+* u'.toValuationSubring :=
  Place.restrictRingIso (RingEquiv.refl F) u.toValuationSubring u'.toValuationSubring
    (fun _ => by subst u'; exact Iff.rfl)

@[scoped simp]
theorem coe_placeCongrEquiv {u u' : Place K F} (h : u = u') (x : u.toValuationSubring) :
    (placeCongrEquiv h x : F) = (x : F) := rfl

/-- Identify residue fields along the restriction equality. -/
def restrictResidueFieldEquiv (hw : w.restrict F = v) :
    (w.restrict F).ResidueField ≃+* IsLocalRing.ResidueField v.toValuationSubring :=
  IsLocalRing.ResidueField.mapEquiv (placeCongrEquiv hw)

omit [FiniteDimensional F F'] in
theorem restrictResidueFieldEquiv_residue (hw : w.restrict F = v)
    (a : (w.restrict F).toValuationSubring) :
    restrictResidueFieldEquiv hw (IsLocalRing.residue _ a)
      = IsLocalRing.residue _ (placeCongrEquiv hw a) :=
  rfl

theorem _root_.AlgebraicCurve.Place.inertiaDeg_eq_inertiaDeg_fiberCenter
    (v : Place K F) (hw : w.restrict F = v) :
    w.inertiaDeg F =
      (fiberCenter F' v hw).asIdeal.inertiaDeg v.toValuationSubring := by
  subst v
  let A := (w.restrict F).toValuationSubring
  let B := integralClosureAt F' (w.restrict F)
  let Q := fiberCenter F' (w.restrict F) (w := w) rfl
  have : Q.asIdeal.LiesOver (IsLocalRing.maximalIdeal A) :=
    fiberCenter_liesOver (F := F) (w := w) rfl
  have : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal Q.ne_bot
  symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal A) Q.asIdeal]
  change _ = Module.finrank (w.restrict F).ResidueField w.ResidueField
  refine Algebra.finrank_eq_of_equiv_equiv
    (RingEquiv.refl (↥A ⧸ IsLocalRing.maximalIdeal A))
    (residueFieldEquivQuotientCenter (F := F) (w := w) rfl) ?_
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change restrictResidueMap F w (IsLocalRing.residue A a) =
    residueFieldEquivQuotientCenter (F := F) (w := w) rfl
      (algebraMap (↥A ⧸ IsLocalRing.maximalIdeal A) (B ⧸ Q.asIdeal) (Ideal.Quotient.mk _ a))
  rw [Ideal.Quotient.algebraMap_mk_of_liesOver, residueFieldEquivQuotientCenter_mk,
    residueOfCenter_apply, restrictResidueMap_residue]
  apply congrArg (IsLocalRing.residue w.toValuationSubring)
  apply Subtype.ext
  change algebraMap F F' (a : F) = algebraMap B F' (algebraMap A B a)
  exact (IsScalarTower.algebraMap_apply A F F' a).symm.trans
    (IsScalarTower.algebraMap_apply A B F' a)

end ResidueDictionary

end AlgebraicCurve.Place.FiberCenterResidueComparison
