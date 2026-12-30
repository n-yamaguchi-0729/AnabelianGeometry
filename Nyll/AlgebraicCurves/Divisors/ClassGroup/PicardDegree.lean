/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The degree exact sequence of the Picard group

The degree-zero Picard group identifies with the kernel of degree on divisor classes.
These definitions retain their existing cohomological names.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Divisor

variable {K F}

theorem degree_eq_zero_of_isPrincipal [HasPrincipalDivisors K F] {D : Divisor K F}
    (hD : D.IsPrincipal) : Divisor.degree D = 0 := by
  obtain ⟨g, _, coeff⟩ := hD
  obtain ⟨A, values, _⟩ := HasPrincipalDivisors.existsUnique_orderDivisor (K := K) g
  have eq : D = A.val := Finsupp.ext fun v => (coeff v).trans (values v).symm
  exact (congrArg degree eq).trans (mem_degZero.mp A.property)

theorem principal_le_degZero [HasPrincipalDivisors K F] :
    Divisor.principal (K := K) (F := F) ≤ Divisor.degZero (K := K) (F := F) :=
  fun _ hd => mem_degZero.mpr (degree_eq_zero_of_isPrincipal (mem_principal.mp hd))

end Divisor

/-- The Picard group, used here as the model of first cohomology with coefficients in Gm. -/
abbrev H1Gm : Type _ := Pic K F

namespace H1Gm

variable {K F}

/-- The cohomology class represented by a divisor. -/
abbrev mk (D : Divisor K F) : H1Gm K F := QuotientAddGroup.mk D

theorem mk_surjective : Function.Surjective (mk (K := K) (F := F)) :=
  QuotientAddGroup.mk_surjective

variable (K F)

/-- Project the inclusion of the degree kernel to divisor classes, then descend. -/
def ofPic0 : Pic0 K F →+ H1Gm K F :=
  QuotientAddGroup.lift (degreeRelations K F)
    ((QuotientAddGroup.mk' (Divisor.principal (K := K) (F := F))).comp
      (Divisor.degZero (K := K) (F := F)).subtype)
    fun D relation => (QuotientAddGroup.eq_zero_iff (D : Divisor K F)).mpr relation

variable {K F} in
@[simp]
theorem ofPic0_mk (D : Divisor.degZero (K := K) (F := F)) :
    ofPic0 K F (Pic0.mk D) = mk (D : Divisor K F) := rfl

theorem ofPic0_injective : Function.Injective (ofPic0 K F) := by
  intro a b same
  apply sub_eq_zero.mp
  have vanish : ofPic0 K F (a - b) = 0 :=
    (map_sub (ofPic0 K F) a b).trans (sub_eq_zero.mpr same)
  obtain ⟨D, rep⟩ := Pic0.mk_surjective (a - b)
  rw [← rep] at vanish ⊢
  exact (QuotientAddGroup.eq_zero_iff D).mpr
    ((QuotientAddGroup.eq_zero_iff (D : Divisor K F)).mp vanish)

variable [HasPrincipalDivisors K F]

/-- The degree homomorphism on divisor classes. -/
def degree : H1Gm K F →+ ℤ :=
  QuotientAddGroup.lift _ Divisor.degree Divisor.principal_le_degZero

@[simp]
theorem degree_mk (D : Divisor K F) : degree K F (mk D) = Divisor.degree D := rfl

@[simp]
theorem degree_ofPic0 (x : Pic0 K F) : degree K F (ofPic0 K F x) = 0 := by
  obtain ⟨D, rep⟩ := Pic0.mk_surjective x
  rw [← rep, ofPic0_mk, degree_mk]
  exact Divisor.mem_degZero.mp D.property

/-- Each degree-zero class has a unique lift, independent of its representative. -/
theorem uniqueLift (x : H1Gm K F) (hx : degree K F x = 0) :
    ∃! y : Pic0 K F, ofPic0 K F y = x := by
  obtain ⟨D, rfl⟩ := mk_surjective x
  let A : Divisor.degZero (K := K) (F := F) := ⟨D, Divisor.mem_degZero.mpr hx⟩
  exact ⟨Pic0.mk A, ofPic0_mk A, fun y hy =>
    ofPic0_injective K F (hy.trans (ofPic0_mk A).symm)⟩

theorem exact_ofPic0_degree :
    (ofPic0 K F).range = (degree K F).ker := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    exact (congrArg (degree K F) hy.symm).trans (degree_ofPic0 K F y)
  · exact fun x hx => (uniqueLift K F x hx).exists

/-- The inverse selects the unique lift of a class in the kernel. -/
def ofPic0Equiv : Pic0 K F ≃+ (degree K F).ker where
  toFun y := ⟨ofPic0 K F y, degree_ofPic0 K F y⟩
  invFun x := Classical.choose (uniqueLift K F x.val x.property).exists
  left_inv y := ofPic0_injective K F
    (Classical.choose_spec (uniqueLift K F (ofPic0 K F y) (degree_ofPic0 K F y)).exists)
  right_inv x := Subtype.ext (Classical.choose_spec (uniqueLift K F x.val x.property).exists)
  map_add' a b := Subtype.ext (map_add (ofPic0 K F) a b)

end H1Gm

end AlgebraicCurve
