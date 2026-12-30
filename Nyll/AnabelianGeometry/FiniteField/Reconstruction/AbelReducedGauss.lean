/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Set.Finite.Lemmas
public import Nyll.AlgebraicCurves.Divisors.Principal.MemPrincipalEllPosAdd
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaMovingPoint

/-! # Every reduced effective canonical divisor occurs in the Gauss correspondence -/

public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {X H : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- If a second representative of the residual divisor misses a point,
adjoining that point preserves uniqueness of the chosen subdivisor. -/
private theorem extend_unique_of_residual_avoids (hH : IsCanonicalClass H)
    (hx : 0 ≤ X) (he : ell X = 1) {Y : Divisor K F}
    (hy : Y ∈ completeLinearSystem (H - X)) (P : Place K F) (hp : Y P = 0) :
    ell (X + pt[P]) = 1 := by
  have hd := ell_sub_point_lt_of_avoids P hy hp
  have hr := hH.riemannRoch P X
  have hr' := hH.riemannRoch P (X + pt[P])
  rw [← sub_sub, map_add, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one] at hr'
  have hl := (ell_pos_iff_completeLinearSystem_nonempty P (X + pt[P])).mpr
    ⟨_, mem_own_completeLinearSystem (add_nonneg hx (Finsupp.single_nonneg.mpr zero_le_one))⟩
  omega

/-- A maximal subdivisor with a unique effective representative has a
unique residual divisor when all the canonical zeros are simple. -/
theorem exists_gaussIncidence_of_reduced (p : Place K F)
    (hH : IsCanonicalClass H) (hh : 0 ≤ H) (hs : ∀ P, H P ≤ 1) :
    ∃ X, GaussIncidence X H := by
  classical
  let S := {D : Divisor K F | 0 ≤ D ∧ D ≤ H ∧ ell D = 1}
  have hf : S.Finite := (Set.finite_Icc 0 H).subset fun _ h => ⟨h.1, h.2.1⟩
  have hc := constantsAreBase_of_deg_eq_one p (IsCurveOver.deg_eq_one_of_isAlgClosed p)
  have hz : (0 : Divisor K F) ∈ S := ⟨le_rfl, hh, ell_zero_eq_one_of_constantsAreBase hc⟩
  obtain ⟨X, ⟨hx, hxH, he⟩, hmax⟩ :=
    Set.exists_max_image S (fun D => D.degree) hf ⟨0, hz⟩
  have hr : 0 ≤ H - X := sub_nonneg.mpr hxH
  have hr' : ell (H - X) = 1 := by
    refine (ell_eq_one_iff_unique_representative p _).mpr
      ⟨_, mem_own_completeLinearSystem hr, fun Y hy => ?_⟩
    apply sub_eq_zero.mp
    apply effective_zero _ (degree_eq_zero_of_isPrincipal hy.2)
    apply sub_nonneg.mpr
    intro P
    by_contra! hlt
    have hyP : 0 ≤ Y P := hy.1 P
    have hsP : (H - X) P ≤ 1 := (sub_le_self H hx P).trans (hs P)
    have hp : Y P = 0 := by omega
    have ht : pt[P] ≤ H - X := by
      intro Q
      by_cases hq : Q = P
      · subst Q
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hq]
        exact hr Q
    have hmem : X + pt[P] ∈ S :=
      ⟨add_nonneg hx (Finsupp.single_nonneg.mpr zero_le_one),
        le_sub_iff_add_le'.mp ht, extend_unique_of_residual_avoids hH hx he hy P hp⟩
    have hle : degree (X + pt[P]) ≤ degree X := hmax _ hmem
    rw [map_add, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one] at hle
    omega
  have hrr := hH.riemannRoch p X
  exact ⟨X, ⟨by omega, he⟩, hx, hH, hxH⟩

end AlgebraicCurve.Divisor
