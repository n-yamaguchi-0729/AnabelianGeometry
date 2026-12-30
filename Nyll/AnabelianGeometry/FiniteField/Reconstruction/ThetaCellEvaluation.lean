/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPartnerSections
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGaussSection

/-! # The open condition in one auxiliary cell -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
  {W X : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Evaluation on a nonzero section of a line is nonzero precisely when
the new point cuts the section space down to zero. -/
theorem evalAtPoint_ne_zero_iff_ell_sub_eq_zero (P : Place K F) (h : ell X = 1)
    {α : LSpace X} (hn : α.val ≠ 0) :
    evalAtPoint X P α ≠ 0 ↔ ell (X - pt[P]) = 0 := by
  constructor
  · intro he
    by_contra hne
    exact he ((evalAtPoint_zero_iff P α).mpr
      (Theta.mem_sub_point_of_ell_one h P (Nat.pos_of_ne_zero hne) α.property))
  · intro he hz
    obtain ⟨β, hb⟩ := exists_evalAtPoint_one_of_drop X P (by omega)
    obtain ⟨c, hc⟩ := exists_smul_of_ell_one h α.property hn β.property
    have heq : c • α = β := Subtype.ext hc
    rw [← heq, map_smul, hz, smul_zero] at hb
    exact zero_ne_one hb

namespace ThetaCycle

/-- In a good auxiliary cell both the theta class and its translate
by the auxiliary point have unique effective representatives. The
representative of the theta class avoids that point. -/
def GoodCell (X : Divisor K F) (P : Place K F) : Prop :=
  IsThetaStar X ∧ ell (X + pt[P]) = 1 ∧ ell (X - pt[P]) = 0

variable [Algebra.EssFiniteType K F]

/-- Good auxiliary cells are exactly the nonvanishing diagonal entries
of the conormal matrix on the regular theta locus. -/
theorem goodCell_iff_eval_ne_zero (P : Place K F) (hw : IsCanonicalClass W)
    (hx : IsThetaStar X) {α : LSpace W} (hα : IsGaussSection X α) :
    GoodCell X P ↔ evalAtPoint W P α ≠ 0 := by
  obtain ⟨hn, x, hmx, y, hmy, he⟩ := hα
  have hxy : x * y ≠ 0 := he ▸ hn
  let a : LSpace X := ⟨x, hmx⟩
  let b : LSpace (W - X) := ⟨y, hmy⟩
  have ha : a.val ≠ 0 := left_ne_zero_of_mul hxy
  have hb : b.val ≠ 0 := right_ne_zero_of_mul hxy
  have hm : a.val * b.val ∈ LSpace W := he ▸ α.property
  have hprod : α = ⟨a.val * b.val, hm⟩ := Subtype.ext he
  have hr := hw.riemannRoch P (X + pt[P])
  rw [← sub_sub, map_add, hx.1, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one] at hr
  have hv : W P = X P + (W - X) P := by rw [sub_apply, add_sub_cancel]
  rw [GoodCell, and_iff_right hx, hprod, evalAtPoint_mul P hv a b hm, mul_ne_zero_iff,
    evalAtPoint_ne_zero_iff_ell_sub_eq_zero P hx.2 ha,
    evalAtPoint_ne_zero_iff_ell_sub_eq_zero P (hx.canonical_sub P hw).2 hb]
  omega

end ThetaCycle

end AlgebraicCurve.Divisor
