/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionFamilies
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionOrderTest

/-! # Order conditions for a moving section at a moving point -/

public section

universe u

namespace AlgebraicCurve.Constructible.LinearFamily

open Divisor LSpace

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {D : Divisor K F}
  {P : I → Place K F} {f : I → LSpace D}

omit [Algebra.EssFiniteType K F] in
private theorem exists_division (R : Place K F) (hf : LinearFamily x f) (hP : PointFamily x P)
    (T : Divisor K F) (n : ℕ) :
    Family x (fun i => ∃ a : LSpace T, a.val ≠ 0 ∧ LSpace.evalAtPoint T (P i) a = 0 ∧
      ∃ h : LSpace (n • T + T), LSpace.evalAtPoint (n • T + T) (P i) h = 1 ∧
        ∃ g : LSpace (D + T), (f i).val * h.val = a.val ^ n * g.val) := by
  apply Family.exists_section R T
  intro J B _ _ y u a hu ha
  have hp := hP.subst hu
  refine ha.value.zero.compl.inter ((ha.evalAtPoint hp).zero.inter ?_)
  apply Family.exists_section R (n • T + T)
  intro L C _ _ z v h hv hh
  refine ((hh.evalAtPoint (hp.subst hv)).equal (Scalar.const z 1)).inter ?_
  apply Family.exists_section R (D + T)
  intro M E _ _ w t g ht hg
  have hf' := ((hf.value.subst hu).subst hv).subst ht
  have ha' := (ha.value.subst hv).subst ht
  exact (hf'.mul (hh.value.subst ht)).equal ((ha'.pow n).mul hg.value)

theorem order_lower (R : Place K F) (hf : LinearFamily x f) (hP : PointFamily x P)
    (m : ℤ) :
    Family x (fun i => (f i).val ≠ 0 ∧ m ≤ (divOf (K := K) (f i).val + D) (P i)) := by
  let T : Divisor K F := Finsupp.single R (2 * (genusFF K F : ℤ) + 1)
  have hT : 2 * (genusFF K F : ℤ) + 1 ≤ T.degree := by
    unfold T
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  refine (hf.value.zero.compl.inter (exists_division R hf hP T m.toNat)).congr ?_
  intro i
  refine and_congr_right fun hn => ?_
  refine (section_order_iff hT m.toNat (P i) hn).symm.trans ?_
  have hp : 0 ≤ (divOf (K := K) (f i).val + D) (P i) :=
    ((effective_divOf_add_iff hn).mpr (f i).property) (P i)
  omega

theorem order_exact (R : Place K F) (hf : LinearFamily x f) (hP : PointFamily x P)
    (m : ℤ) :
    Family x (fun i => (f i).val ≠ 0 ∧ (divOf (K := K) (f i).val + D) (P i) = m) := by
  refine ((hf.order_lower R hP m).inter (hf.order_lower R hP (m + 1)).compl).congr ?_
  intro i
  constructor
  · rintro ⟨⟨hn, h₁⟩, h₂⟩
    have h₃ : ¬m + 1 ≤ (divOf (K := K) (f i).val + D) (P i) := fun h => h₂ ⟨hn, h⟩
    exact ⟨hn, by omega⟩
  · rintro ⟨hn, he⟩
    exact ⟨⟨hn, he.ge⟩, fun ⟨_, h⟩ => by omega⟩

end AlgebraicCurve.Constructible.LinearFamily
