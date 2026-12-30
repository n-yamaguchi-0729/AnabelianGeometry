/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalEquation

/-! # Sections at a pair of the theta fiber -/

public section

namespace AlgebraicCurve.Divisor.Theta

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {A B W D : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- A point condition satisfied by one nonzero section of a
one-dimensional space is satisfied by every section. -/
theorem mem_sub_point_of_ell_one (hd : ell D = 1) (P : Place K F)
    (h : 0 < ell (D - pt[P])) {f : F} (hf : f ∈ LSpace D) :
    f ∈ LSpace (D - pt[P]) := by
  have : Module.Finite K (LSpace D) := Module.finite_of_finrank_pos
    (show 0 < ell D by rw [hd]; exact Nat.one_pos)
  have hle : LSpace (D - pt[P]) ≤ LSpace D :=
    lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
  have he : LSpace (D - pt[P]) = LSpace D := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hle' : ell (D - pt[P]) ≤ ell D := Submodule.finrank_mono hle
    change ell (D - pt[P]) = ell D
    omega
  rw [he]
  exact hf

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Evaluation at all points detects any nonzero section. -/
theorem eq_zero_of_forall_evalAtPoint (P : Place K F) (f : LSpace D)
    (h : ∀ Q, evalAtPoint D Q f = 0) : f.val = 0 := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places P
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset (divOf f.val + D).support
  have he := Finsupp.notMem_support_iff.mp hQ
  rw [add_apply, divOf_coeff] at he
  by_contra hne
  have hm := (evalAtPoint_zero_iff Q f).mp (h Q)
  have hh := (mem_lSpace_iff_ord.mp hm).resolve_left hne Q
  rw [sub_apply, Finsupp.single_eq_same] at hh
  omega

variable [Algebra.EssFiniteType K F] {P Q : Place K F}

/-- Both pencil sections vanish at both points, and each shifted
section vanishes at the opposite point. -/
theorem partner_sections (hA : IsBasePointFreePencil A) (hb : OutsideTheta B)
    (hw : IsCanonicalClass W) (h : (P, Q) ∈ thetaFiber A B)
    {a b : F} (ha : a ∈ LSpace (A - pt[P])) (ha' : b ∈ LSpace (A - pt[Q]))
    (s : LSpace (W - B + pt[P])) (t : LSpace (B + pt[Q])) :
    a ∈ LSpace (A - pt[P] - pt[Q]) ∧ b ∈ LSpace (A - pt[Q] - pt[P]) ∧
      s.val ∈ LSpace (W - B + pt[P] - pt[Q]) ∧ t.val ∈ LSpace (B + pt[Q] - pt[P]) := by
  have hs := (mem_thetaFiber_swap_iff hw hb.1 P Q).mpr h
  refine ⟨mem_sub_point_of_ell_one (hA.2 P) Q h.1 ha,
    mem_sub_point_of_ell_one (hA.2 Q) P hs.1 ha', ?_, ?_⟩
  · apply mem_sub_point_of_ell_one ((hb.canonical_sub P hw).add_point P).2 Q _ s.property
    rw [show W - B + pt[P] - pt[Q] = W - B - pt[Q] + pt[P] by abel]
    exact hs.2
  · apply mem_sub_point_of_ell_one (hb.add_point Q).2 P _ t.property
    rw [show B + pt[Q] - pt[P] = B - pt[P] + pt[Q] by abel]
    exact h.2

/-- In the complementary line of the pencil residual class, the
coefficient at the second point is nonzero. -/
theorem exists_partner_complement (hd : A.degree = (genusFF K F : ℤ) + 1)
    (hA : IsBasePointFreePencil A) (hb : OutsideTheta B) (hw : IsCanonicalClass W)
    (h : (P, Q) ∈ thetaFiber A B) :
    ∃ γ : LSpace (W - (A - pt[P] - pt[Q])),
      evalAtPoint (W - (A - pt[P] - pt[Q])) Q γ = 1 := by
  have hθ := ((mem_thetaFiber_iff_regular hd hA hb P Q).mp h).1
  have he := hθ.canonical_sub P hw
  have hh := hw.riemannRoch P (A - pt[P])
  rw [hA.2, map_sub, hd, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed] at hh
  apply exists_evalAtPoint_one_of_drop
  rw [he.2, show W - (A - pt[P] - pt[Q]) - pt[Q] = W - (A - pt[P]) by abel]
  omega

end AlgebraicCurve.Divisor.Theta
