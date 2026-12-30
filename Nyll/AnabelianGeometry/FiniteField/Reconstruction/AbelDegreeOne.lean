/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.Divisors.Principal.MemPrincipalEllPosAdd
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorTransport
public import Nyll.JacobianVarieties.Picard.AbelJacobi.PositiveGenusPointSeparation

/-! # Degree-one representatives in the pointed ordinary Jacobian -/

public section

universe u

namespace AlgebraicCurve

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] (m : Modulus K F) (p : Place K F) (hp : m p = 0)

local notation "a₁" => m.classAbel p hp (IsCurveOver.deg_eq_one_of_isAlgClosed p)

/-- Every degree-zero class admits a degree-one representative in the
pointed Abel coordinates. The added base point is recorded explicitly. -/
theorem Modulus.exists_degree_one_classAbel (z : m.ClassGroupZero) :
    ∃ D : Divisor K F, D.degree = 1 ∧ Divisor.evaluation a₁ D = z := by
  obtain ⟨E, he⟩ := QuotientAddGroup.mk_surjective (z - a₁ p)
  refine ⟨E.val + Finsupp.single p 1, ?_, ?_⟩
  · rw [map_add, Divisor.mem_degZero.mp E.property.2, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one, zero_add]
  · rw [map_add, m.evaluation_classAbel_degreeZero p hp
      (IsCurveOver.deg_eq_one_of_isAlgClosed p) E, Divisor.evaluation_single, one_zsmul]
    exact (congrArg (fun t => t + a₁ p) he).trans (sub_add_cancel z _)

/-- A degree-one divisor represents the given point exactly when their
difference is principal. -/
theorem Modulus.degree_one_classAbel_eq_iff (hm : m = 0) (D : Divisor K F)
    (hd : D.degree = 1) (q : Place K F) :
    Divisor.evaluation a₁ D = a₁ q ↔
      Divisor.IsPrincipal (D - Finsupp.single q 1) := by
  rw [m.isPrincipal_iff_degree_and_classAbel hm p hp
    (IsCurveOver.deg_eq_one_of_isAlgClosed p), map_sub, hd, Divisor.degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one, sub_self,
    map_sub, Divisor.evaluation_single, one_zsmul, sub_eq_zero]
  exact ⟨fun h => ⟨rfl, h⟩, And.right⟩

variable [Algebra.EssFiniteType K F]

/-- The ordinary class-valued Abel map separates places in positive genus. -/
theorem Modulus.classAbel_injective_of_genus_pos (hm : m = 0) (hg : 0 < genusFF K F) :
    Function.Injective a₁ := by
  intro v w he
  apply eq_of_single_sub_single_principal_of_genus_pos hg v w
  have hd : Divisor.degree (Finsupp.single v (1 : ℤ)) = 1 := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  rw [← m.degree_one_classAbel_eq_iff p hp hm _ hd, Divisor.evaluation_single, one_zsmul]
  exact he

namespace Divisor

/-- A geometric point imposes one condition on the canonical system.
Indeed two sections of a point would yield a principal difference with
any other point, forcing genus zero. -/
theorem ell_single_le_one_of_genus_pos (hg : 0 < genusFF K F) :
    ell (Finsupp.single p 1) ≤ 1 := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨q, hq⟩ := exists_ne p
  by_contra! hlo
  have h := ell_le_ell_sub_single_add_deg (Finsupp.single p 1) q
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at h
  apply hq
  symm
  apply eq_of_single_sub_single_principal_of_genus_pos hg p q
  refine mem_principal.mp (principal_of_section ?_ (by omega))
  rw [map_sub, degree_single, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed p,
    IsCurveOver.deg_eq_one_of_isAlgClosed q, sub_self]

end Divisor

end AlgebraicCurve
