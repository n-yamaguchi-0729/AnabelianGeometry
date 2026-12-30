/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Mathlib.NumberTheory.RatFunc.Ostrowski

/-!
# Classification

Ostrowski's theorem separates finite places from the place at infinity. Over algebraically closed
constants, the finite places correspond to base-field points.
-/

@[expose] public section

noncomputable section

open Polynomial IsDedekindDomain WithZero IsLocalRing
open scoped Polynomial

namespace AlgebraicCurve

namespace RationalFunctionField

variable (K : Type*) [Field K]

section PlaceInfty

variable [DecidableEq (RatFunc K)]

instance instNontrivialInftyValueGroup :
    Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass
      (RatFunc.inftyValuation K))) :=
  nontrivial_valueGroup_inftyValuation K

theorem placeInfty_ne_ofHeightOneSpectrum (w : HeightOneSpectrum K[X]) :
    placeInfty K ≠ Place.ofHeightOneSpectrum w := by
  intro h
  have hX := algebraMap_mem_ofHeightOneSpectrum K w X
  rw [RatFunc.algebraMap_X, ← h, placeInfty_toValuationSubring] at hX
  exact X_not_mem_inftyValuationSubring K hX

end PlaceInfty

variable {K}

theorem eq_ofHeightOneSpectrum_or_eq_placeInfty [DecidableEq (RatFunc K)]
    (v : Place K (RatFunc K)) :
    (∃ w : HeightOneSpectrum K[X], v = Place.ofHeightOneSpectrum w) ∨ v = placeInfty K := by
  have place_eq_of_isEquiv (w : Place K (RatFunc K)) (q : Valuation (RatFunc K) ℤᵐ⁰)
      (hq : q.valuationSubring = w.toValuationSubring) (hvq : v.adicValuation.IsEquiv q) :
      v = w :=
    Place.ext (v.adicValuation_valuationSubring.symm.trans
      (((Valuation.isEquiv_iff_valuationSubring _ _).mp hvq).trans hq))
  rcases le_or_gt (v.adicValuation (RatFunc.X : RatFunc K)) 1 with hx | hx
  · obtain ⟨w, hw⟩ := RatFunc.valuation_isEquiv_adic_of_valuation_X_le_one hx
    exact Or.inl ⟨w, place_eq_of_isEquiv (Place.ofHeightOneSpectrum w)
      (w.valuation (RatFunc K)) rfl hw⟩
  · exact Or.inr (place_eq_of_isEquiv (placeInfty K) (RatFunc.inftyValuation K)
      (placeInfty_toValuationSubring K).symm
      (RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hx))

/-- Infinity is the unique rational place outside the polynomial height-one spectrum. -/
theorem eq_placeInfty_iff_forall_ne_ofHeightOneSpectrum [DecidableEq (RatFunc K)]
    (v : Place K (RatFunc K)) :
    v = placeInfty K ↔ ∀ w : HeightOneSpectrum K[X], v ≠ Place.ofHeightOneSpectrum w := by
  refine ⟨fun h w => h ▸ placeInfty_ne_ofHeightOneSpectrum K w, fun hv => ?_⟩
  exact (eq_ofHeightOneSpectrum_or_eq_placeInfty v).resolve_left fun ⟨w, hw⟩ => hv w hw

variable (K)

theorem placeOfPoint_ne_placeInfty [DecidableEq (RatFunc K)] (a : K) :
    placeOfPoint K a ≠ placeInfty K :=
  (placeInfty_ne_ofHeightOneSpectrum K
    (heightOneSpectrumOfIrreducible K (irreducible_X_sub_C a))).symm

theorem exists_eq_placeOfPoint [IsAlgClosed K] (w : HeightOneSpectrum K[X]) :
    ∃ a : K, Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w = placeOfPoint K a := by
  classical
  obtain ⟨p, hp, hspan⟩ := exists_irreducible_span K w
  let q := normalize p
  have hpq : Associated p q := associated_normalize p
  have hq1 : q.natDegree = 1 := natDegree_eq_of_degree_eq_some
    (IsAlgClosed.degree_eq_one_of_irreducible K (hpq.irreducible hp))
  have hqm : q.Monic := Polynomial.monic_normalize hp.ne_zero
  let a := -q.coeff 0
  have hq : q = X - C a :=
    (hqm.eq_X_add_C hq1).trans (by
      change X + C (q.coeff 0) = X - C (-q.coeff 0)
      rw [map_neg, sub_neg_eq_add])
  refine ⟨a, congrArg (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K))
    (HeightOneSpectrum.ext ?_)⟩
  exact hspan.trans ((Ideal.span_singleton_eq_span_singleton.mpr hpq).trans
    (congrArg (fun x => Ideal.span {x}) hq))

theorem eq_placeOfPoint_or_eq_placeInfty [IsAlgClosed K] [DecidableEq (RatFunc K)]
    (v : Place K (RatFunc K)) :
    (∃ a : K, v = placeOfPoint K a) ∨ v = placeInfty K := by
  refine (eq_ofHeightOneSpectrum_or_eq_placeInfty v).imp ?_ id
  rintro ⟨w, rfl⟩
  exact exists_eq_placeOfPoint K w

/-- The rational-function place associated with a finite point or the point at infinity. -/
def ofOption [DecidableEq (RatFunc K)] : Option K → Place K (RatFunc K) :=
  Option.elim' (placeInfty K) (placeOfPoint K)

/-- Over an algebraically closed field, finite points and infinity classify all rational places. -/
theorem ofOption_bijective [IsAlgClosed K] [DecidableEq (RatFunc K)] :
    Function.Bijective (ofOption K) := by
  refine ⟨Option.injective_iff.mpr ⟨placeOfPoint_injective K, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    exact placeOfPoint_ne_placeInfty K a ha
  · intro v
    exact (eq_placeOfPoint_or_eq_placeInfty K v).elim
      (fun ⟨a, h⟩ => ⟨some a, h.symm⟩)
      (fun h => ⟨none, h.symm⟩)

/-- The classification by base-field points, with none representing the place at infinity. -/
def placeEquivOption [IsAlgClosed K] [DecidableEq (RatFunc K)] :
    Place K (RatFunc K) ≃ Option K :=
  (Equiv.ofBijective (ofOption K) (ofOption_bijective K)).symm
@[simp]
theorem placeEquivOption_symm_some [IsAlgClosed K] [DecidableEq (RatFunc K)] (a : K) :
    (placeEquivOption K).symm (some a) = placeOfPoint K a := rfl
@[simp]
theorem placeEquivOption_symm_none [IsAlgClosed K] [DecidableEq (RatFunc K)] :
    (placeEquivOption K).symm none = placeInfty K := rfl
@[simp]
theorem placeEquivOption_placeOfPoint [IsAlgClosed K] [DecidableEq (RatFunc K)] (a : K) :
    placeEquivOption K (placeOfPoint K a) = some a :=
  (Equiv.ofBijective (ofOption K) (ofOption_bijective K)).symm_apply_apply (some a)
@[simp]
theorem placeEquivOption_placeInfty [IsAlgClosed K] [DecidableEq (RatFunc K)] :
    placeEquivOption K (placeInfty K) = none :=
  (Equiv.ofBijective (ofOption K) (ofOption_bijective K)).symm_apply_apply none

end RationalFunctionField

end AlgebraicCurve
