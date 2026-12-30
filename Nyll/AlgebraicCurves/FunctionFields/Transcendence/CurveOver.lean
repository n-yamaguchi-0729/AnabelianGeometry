/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Curve data and the supply of places

The class imposes conditions on principal divisors, residues and differentials.
Finite generation and separability are separate hypotheses.
-/

@[expose] public section
open KaehlerDifferential

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- Function field conditions for a curve over the base field. -/
class IsCurveOver : Prop extends HasPrincipalDivisors K F where
  /-- All residue extensions are finite. -/
  finiteResidue : ∀ v : Place K F, Module.Finite K v.ResidueField
  /-- The module of differentials is free of rank one. -/
  kaehler_free_rank_one : Module.Free F Ω[F⁄K] ∧ Module.finrank F Ω[F⁄K] = 1

namespace IsCurveOver
variable {K F}

theorem hasPrincipalDivisors [h : IsCurveOver K F] : HasPrincipalDivisors K F :=
  h.toHasPrincipalDivisors

instance instFiniteResidue [IsCurveOver K F] (v : Place K F) : v.FiniteResidue :=
  { finite := IsCurveOver.finiteResidue v }

theorem finite_residueField [IsCurveOver K F] (v : Place K F) :
    Module.Finite K v.ResidueField :=
  Place.FiniteResidue.finite

instance instFreeKaehler [h : IsCurveOver K F] : Module.Free F Ω[F⁄K] :=
  h.kaehler_free_rank_one.left

theorem finrank_kaehler [h : IsCurveOver K F] : Module.finrank F Ω[F⁄K] = 1 :=
  h.kaehler_free_rank_one.right

instance instNontrivialKaehler [IsCurveOver K F] : Nontrivial Ω[F⁄K] := by
  rcases subsingleton_or_nontrivial Ω[F⁄K] with h | h
  · have z : Module.finrank F Ω[F⁄K] = 0 := Module.finrank_zero_of_subsingleton
    exact (zero_ne_one (z.symm.trans finrank_kaehler)).elim
  · exact h

end IsCurveOver

namespace Place
variable {K F}

/-- The constants identify the residue field at every finite place over a closed field. -/
noncomputable def residueConstants [IsAlgClosed K] (v : Place K F)
    [Module.Finite K v.ResidueField] : K ≃ₐ[K] v.ResidueField :=
  have : Algebra.IsIntegral K v.ResidueField := Algebra.IsIntegral.of_finite _ _
  AlgEquiv.ofBijective (Algebra.ofId K v.ResidueField)
    (show Function.Bijective (algebraMap K v.ResidueField) from
      IsAlgClosed.algebraMap_bijective_of_isIntegral)

theorem deg_eq_one_of_isAlgClosed_of_finite [IsAlgClosed K] (v : Place K F)
    [Module.Finite K v.ResidueField] : v.deg = 1 := by
  change Module.finrank K v.ResidueField = 1
  rw [← v.residueConstants.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem deg_eq_one_of_isAlgClosed [IsAlgClosed K] (v : Place K F) (hv : v.deg ≠ 0) :
    v.deg = 1 := by
  have : Module.Finite K v.ResidueField := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hv)
  exact v.deg_eq_one_of_isAlgClosed_of_finite

private theorem unique_shift (v : Place K F) {x : F} {a b : K}
    (ha : v.VanishesAt (x - algebraMap K F a))
    (hb : v.VanishesAt (x - algebraMap K F b)) : a = b := by
  have h := v.vanishesAt_iff.mp (hb.sub ha)
  rw [sub_sub_sub_cancel_left, ← map_sub, v.ord_algebraMap] at h
  exact sub_eq_zero.mp ((map_eq_zero (algebraMap K F)).mp (h.resolve_right (lt_irrefl _)))

end Place

namespace IsCurveOver
variable {K F}

theorem forall_deg_eq_one_of_isAlgClosed [IsAlgClosed K] [IsCurveOver K F] :
    ∀ w : Place K F, w.deg = 1 := by
  intro v
  have : Module.Finite K v.ResidueField := finite_residueField v
  exact v.deg_eq_one_of_isAlgClosed_of_finite

theorem deg_eq_one_of_isAlgClosed [IsAlgClosed K] [IsCurveOver K F] (v : Place K F) :
    v.deg = 1 :=
  forall_deg_eq_one_of_isAlgClosed v

/-- A pole of a function stays a pole of every translate by a constant.
Thus every constant is attained at some zero of the corresponding translate. -/
private theorem shift_has_zero [HasPrincipalDivisors K F] (w : Place K F) (hw : 0 < w.deg)
    {t : F} (pole : w.ord t < 0) (a : K) :
    ∃ v : Place K F, v.VanishesAt (t - algebraMap K F a) := by
  have nt : t ≠ 0 := fun e => (lt_irrefl (0 : ℤ)) (by simpa only [e, w.ord_zero] using pole)
  have same : w.ord (t - algebraMap K F a) = w.ord t := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, sub_zero]
    rw [sub_eq_add_neg, ← map_neg]
    exact w.ord_add_eq_of_lt nt ((map_ne_zero (algebraMap K F)).mpr (neg_ne_zero.mpr ha))
      (by rw [w.ord_algebraMap]; exact pole)
  have nz : t - algebraMap K F a ≠ 0 := by
    intro e
    rw [e, w.ord_zero] at same
    exact pole.ne same.symm
  obtain ⟨v, hv⟩ := HasPrincipalDivisors.exists_ord_pos_of_ord_neg nz (same.trans_lt pole) hw
  exact ⟨v, v.vanishesAt_iff.mpr (.inr hv)⟩

theorem infinite_places [IsAlgClosed K] [IsCurveOver K F] (w₀ : Place K F) :
    Infinite (Place K F) := by
  obtain ⟨x, pos⟩ := w₀.exists_ord_eq_one
  have pole : w₀.ord x⁻¹ < 0 := by rw [w₀.ord_inv, pos]; decide
  have hw : 0 < w₀.deg := by rw [deg_eq_one_of_isAlgClosed w₀]; exact zero_lt_one
  let point (a : K) := (shift_has_zero w₀ hw pole a).choose
  have value (a : K) : (point a).VanishesAt (x⁻¹ - algebraMap K F a) :=
    (shift_has_zero w₀ hw pole a).choose_spec
  apply Infinite.of_injective point
  intro a b e
  exact Place.unique_shift (point b) (by rw [← e]; exact value a) (value b)

theorem eq_zero_of_vanishesAt_off_finite [IsAlgClosed K] [IsCurveOver K F]
    [Nonempty (Place K F)] {f : F} (S : Set (Place K F)) (hS : S.Finite)
    (h : ∀ w, w ∉ S → w.VanishesAt f) : f = 0 := by
  have : Infinite (Place K F) := infinite_places (Classical.choice ‹Nonempty (Place K F)›)
  have finite := hS.union (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) f)
  have outside : ∃ w : Place K F, w ∉ S ∪ {v | v.ord f ≠ 0} := by
    by_contra! all
    exact Set.infinite_univ (finite.subset fun w _ => all w)
  obtain ⟨w, hw⟩ := outside
  have out : w ∉ S := fun e => hw (.inl e)
  exact (w.vanishesAt_iff.mp (h w out)).resolve_right (fun pos => hw (.inr pos.ne'))

end IsCurveOver
end AlgebraicCurve
