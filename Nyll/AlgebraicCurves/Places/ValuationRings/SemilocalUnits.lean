/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.Cofinite

/-!
# Units at a specified set of places

The subgroup consists of the original nonzero field elements whose orders
vanish at every place of the specified set. It is the common function-group
presentation of the units of the corresponding semilocal ring. No additive
map or comparison with another function field is part of this definition.

At a finite nonempty set of rational places, every regular function becomes
such a unit after adding a suitable constant. The constant is chosen outside
the finitely many negatives of the original residue values.
-/

@[expose] public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Original nonzero functions that are units at every specified place. -/
def semilocalUnits (S : Set (Place K F)) : Subgroup Fˣ where
  carrier := {u | ∀ P ∈ S, P.ord (u : F) = 0}
  one_mem' := fun P _ => P.ord_one
  mul_mem' := by
    intro u v hu hv P hP
    change P.ord ((u : F) * (v : F)) = 0
    rw [P.ord_mul u.ne_zero v.ne_zero, hu P hP, hv P hP, add_zero]
  inv_mem' := by
    intro u hu P hP
    rw [Units.val_inv_eq_inv_val, P.ord_inv, hu P hP, neg_zero]

/-- Membership retains the original integer orders at the original places. -/
theorem mem_semilocalUnits (S : Set (Place K F)) (u : Fˣ) :
    u ∈ semilocalUnits S ↔ ∀ P ∈ S, P.ord (u : F) = 0 := Iff.rfl

/-- The original embedding of nonzero constants into the original semilocal
unit group. No choice of a residue value or a field comparison is involved. -/
def constantSemilocalUnits (S : Set (Place K F)) : Kˣ →* semilocalUnits S :=
  (Units.map (algebraMap K F).toMonoidHom).codRestrict (semilocalUnits S)
    (fun a P _ => P.ord_algebraMap (a : K))

/-- The constant embedding retains the original field value. -/
theorem constantSemilocalUnits_apply (S : Set (Place K F)) (a : Kˣ) :
    ((constantSemilocalUnits S a).val : F) = algebraMap K F (a : K) := rfl

/-- The constant embedding is injective because the original field map is. -/
theorem constantSemilocalUnits_injective (S : Set (Place K F)) :
    Function.Injective (constantSemilocalUnits S) := by
  intro a b hab
  apply Units.ext
  apply (algebraMap K F).injective
  exact congrArg (fun u : semilocalUnits S => (u.val : F)) hab

/-- Membership in the original constant-unit subgroup is exactly membership
of the original value in the base field. Its nonzero witness comes from the
unit itself. -/
theorem mem_range_constantSemilocalUnits_iff (S : Set (Place K F))
    (u : semilocalUnits S) :
    u ∈ (constantSemilocalUnits S).range ↔
      (u.val : F) ∈ Set.range (algebraMap K F) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(a : K), congrArg (fun t : semilocalUnits S => (t.val : F)) ha⟩
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      intro hz
      apply u.val.ne_zero
      rw [← ha, hz, map_zero]
    refine ⟨Units.mk0 a ha0, ?_⟩
    apply Subtype.ext
    apply Units.ext
    exact ha

/-- Every actual residue value of a semilocal unit at one of its boundary
places is nonzero. The local unit is supplied by the original zero order. -/
theorem semilocalUnits_hasValue_ne_zero (S : Set (Place K F))
    (P : Place K F) (hP : P ∈ S) (u : semilocalUnits S) (a : K)
    (hvalue : P.HasValue (u.val : F) a) : a ≠ 0 := by
  obtain ⟨hm, hunit⟩ := P.exists_isUnit_of_ord_eq_zero u.val.ne_zero (u.property P hP)
  have hres := (IsLocalRing.residue_ne_zero_iff_isUnit
    (⟨(u.val : F), hm⟩ : P.toValuationSubring)).mpr hunit
  intro ha
  apply hres
  calc
    IsLocalRing.residue P.toValuationSubring ⟨(u.val : F), hm⟩ =
        algebraMap K P.ResidueField a := hvalue.residue_eq
    _ = 0 := by rw [ha, map_zero]

/-- Outside the actual finite set of excluded boundary values, adding the
constant gives an actual semilocal unit with its original value equality. -/
theorem eventually_exists_add_constant_semilocalUnit [Infinite K]
    (S : Finset (Place K F)) (hS : S.Nonempty)
    (hRat : ∀ P ∈ S, P.IsRational)
    {y : F} (hreg : ∀ P ∈ S, 0 ≤ P.ord y) :
    ∀ᶠ b in Filter.cofinite, ∃ u : semilocalUnits (S : Set (Place K F)),
      (u.val : F) = y + algebraMap K F b := by
  classical
  by_cases hy : y = 0
  · subst y
    exact (Filter.eventually_cofinite_ne (0 : K)).mono fun b hb => by
      refine ⟨constantSemilocalUnits (S : Set (Place K F)) (Units.mk0 b hb), ?_⟩
      calc
        ((constantSemilocalUnits (S : Set (Place K F)) (Units.mk0 b hb)).val : F) =
            algebraMap K F b :=
          (constantSemilocalUnits_apply (S : Set (Place K F)) (Units.mk0 b hb)).trans
            (congrArg (algebraMap K F) (Units.val_mk0 hb))
        _ = (0 : F) + algebraMap K F b := (zero_add _).symm
  · let B : Finset K := S.image (fun P => -P.evalAt y)
    exact B.eventually_cofinite_notMem.mono fun b hb => by
      have hne (P : Place K F) (hP : P ∈ S) : P.evalAt y + b ≠ 0 := by
        intro hz
        apply hb
        apply Finset.mem_image.mpr
        refine ⟨P, hP, ?_⟩
        calc
          -P.evalAt y = -P.evalAt y + 0 := (add_zero _).symm
          _ = -P.evalAt y + (P.evalAt y + b) :=
            congrArg (fun z : K => -P.evalAt y + z) hz.symm
          _ = b := neg_add_cancel_left _ _
      have hvalue (P : Place K F) (hP : P ∈ S) :
          P.HasValue (y + algebraMap K F b) (P.evalAt y + b) :=
        (P.hasValue_evalAt_of_ord_nonneg (hRat P hP) y hy (hreg P hP)).add
          (P.hasValue_algebraMap b)
      obtain ⟨P₀, hP₀⟩ := hS
      have hsum : y + algebraMap K F b ≠ 0 := (hvalue P₀ hP₀).ne_zero (hne P₀ hP₀)
      let u : Fˣ := Units.mk0 (y + algebraMap K F b) hsum
      have hu : u ∈ semilocalUnits (S : Set (Place K F)) := by
        intro P hP
        exact (hvalue P hP).ord_eq_zero (hne P hP)
      exact ⟨⟨u, hu⟩, rfl⟩

/-- A suitable constant makes a function regular at finitely many rational
places into an actual unit at all those same places. The unit is constructed
in the original field, with its value equality retained. -/
theorem exists_add_constant_semilocalUnit [Infinite K]
    (S : Finset (Place K F)) (hS : S.Nonempty)
    (hRat : ∀ P ∈ S, P.IsRational)
    {y : F} (hreg : ∀ P ∈ S, 0 ≤ P.ord y) :
    ∃ (b : K) (u : semilocalUnits (S : Set (Place K F))),
      (u.val : F) = y + algebraMap K F b :=
  (eventually_exists_add_constant_semilocalUnit S hS hRat hreg).exists

/-- Over algebraically closed curve constants the original places are
rational, so the same constant shift needs no residue-value choices. -/
theorem exists_add_constant_semilocalUnit_of_isAlgClosed
    [IsCurveOver K F] [IsAlgClosed K]
    (S : Finset (Place K F)) (hS : S.Nonempty)
    {y : F} (hreg : ∀ P ∈ S, 0 ≤ P.ord y) :
    ∃ (b : K) (u : semilocalUnits (S : Set (Place K F))),
      (u.val : F) = y + algebraMap K F b := by
  apply exists_add_constant_semilocalUnit S hS
    (fun P _ => P.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed P)) hreg

end AlgebraicCurve
