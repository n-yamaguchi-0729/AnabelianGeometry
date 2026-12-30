/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors

/-!
# Degree-zero divisors on the rational line

Normalize the polynomial at a finite place to be monic. Subtracting the
degree at infinity is additive, and the image of each singleton is principal.
This reduces the claim for all divisors to the formula for one polynomial.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_isPrincipal_of_degree_eq_zero

open _root_.AlgebraicCurve
open _root_.IsDedekindDomain
open _root_.Polynomial

noncomputable section

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace RationalFunctionField
open _root_.AlgebraicCurve.RationalFunctionField
namespace W2B
open _root_.AlgebraicCurve.RationalFunctionField
open _root_.AlgebraicCurve

variable {K : Type*} [Field K]

theorem ord_prod {F : Type*} [Field F] [Algebra K F] (v : Place K F) {ι : Type*} (s : Finset ι)
    (g : ι → F) (hg : ∀ i ∈ s, g i ≠ 0) :
    v.ord (∏ i ∈ s, g i) = ∑ i ∈ s, v.ord (g i) := by
  let order : Fˣ →* Multiplicative ℤ :=
    { toFun := fun a => Multiplicative.ofAdd (v.ord (a : F))
      map_one' := congrArg Multiplicative.ofAdd v.ord_one
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (v.ord_mul a.ne_zero b.ne_zero) }
  let unitAt (i : ↥s) : Fˣ := Units.mk0 (g i) (hg i i.property)
  have h := congrArg Multiplicative.toAdd (map_prod order unitAt s.attach)
  rw [toAdd_prod] at h
  change v.ord ((↑(∏ i ∈ s.attach, unitAt i) : F)) =
    ∑ i ∈ s.attach, v.ord (g i) at h
  rw [Units.coe_prod] at h
  change v.ord (∏ i ∈ s.attach, g i) = ∑ i ∈ s.attach, v.ord (g i) at h
  rw [Finset.prod_attach] at h
  exact h.trans (Finset.sum_attach s (fun i => v.ord (g i)))

/-- Finite places are those represented on the affine chart. -/
abbrev IsFinite (v : Place K (RatFunc K)) : Prop :=
  ∃ w : HeightOneSpectrum K[X], v = Place.ofHeightOneSpectrum w

/-- Height-one prime representing the finite place. -/
def spec {v : Place K (RatFunc K)} (hv : IsFinite v) : HeightOneSpectrum K[X] := hv.choose

theorem eq_ofHeightOneSpectrum_spec {v : Place K (RatFunc K)} (hv : IsFinite v) :
    v = Place.ofHeightOneSpectrum (spec hv) := hv.choose_spec

theorem monicRepresentative (v : Place K (RatFunc K)) :
    ∃ q : K[X], q.Monic ∧ (∀ hv : IsFinite v, (spec hv).asIdeal = Ideal.span {q}) ∧
      (¬ IsFinite v → q = 1) := by
  classical
  by_cases h : IsFinite v
  · obtain ⟨p, hp, span⟩ := exists_irreducible_span K (spec h)
    refine ⟨normalize p, Polynomial.monic_normalize hp.ne_zero, fun _ => ?_,
      fun no => (no h).elim⟩
    exact span.trans (Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize p))
  · exact ⟨1, Polynomial.monic_one, fun hv => (h hv).elim, fun _ => rfl⟩

/-- The monic equation of the finite point, or the constant one at infinity. -/
def gen (v : Place K (RatFunc K)) : K[X] := (monicRepresentative v).choose

theorem span_gen {v : Place K (RatFunc K)} (hv : IsFinite v) :
    (spec hv).asIdeal = Ideal.span {gen v} :=
  (monicRepresentative v).choose_spec.2.1 hv

theorem gen_of_not_isFinite {v : Place K (RatFunc K)} (hv : ¬ IsFinite v) : gen v = 1 :=
  (monicRepresentative v).choose_spec.2.2 hv

theorem gen_ne_zero (v : Place K (RatFunc K)) : gen v ≠ 0 :=
  (monicRepresentative v).choose_spec.1.ne_zero

theorem algebraMap_gen_ne_zero (v : Place K (RatFunc K)) :
    algebraMap K[X] (RatFunc K) (gen v) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (gen_ne_zero v)

open _root_.AlgebraicCurves.Places.Rational.Proofs in
open RationalFunctionField_degree_eq_zero_of_forall_eq_ord_algebraMap in
private theorem divisorEquation [DecidableEq (RatFunc K)] (u v : Place K (RatFunc K)) :
    u.ord (algebraMap K[X] (RatFunc K) (gen v)) =
      (Finsupp.single v (1 : ℤ) + Finsupp.single (placeInfty K) (-(v.deg : ℤ))) u := by
  classical
  by_cases h : IsFinite v
  · have prime := (spec h).isPrime
    rw [span_gen h] at prime
    have irr := ((Ideal.span_singleton_prime (gen_ne_zero v)).mp prime).irreducible
    have eq : heightOneSpectrumOfIrreducible K irr = spec h :=
      HeightOneSpectrum.ext (span_gen h).symm
    have point : finitePlace K irr = v :=
      (congrArg (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K)) eq).trans
        (eq_ofHeightOneSpectrum_spec h).symm
    have degree : v.deg = (gen v).natDegree :=
      (congrArg Place.deg (eq_ofHeightOneSpectrum_spec h)).trans (deg_ofHeightOneSpectrum K
        (span_gen h))
    have formula := AlgebraicCurve.RationalFunctionField.WFj.single_add_single_apply_eq_ord
      (placeInfty_ne_ofHeightOneSpectrum K) irr u
    rw [point, ← degree] at formula
    exact formula.symm
  · have inf := (eq_ofHeightOneSpectrum_or_eq_placeInfty v).resolve_left h
    rw [gen_of_not_isFinite h, map_one, Place.ord_one, inf, deg_placeInfty, Nat.cast_one,
      ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, FunLike.coe_zero, Pi.zero_apply]

open Classical in
theorem ord_gen_of_isFinite {u : Place K (RatFunc K)} (hu : IsFinite u) (v : Place K (RatFunc K)) :
    u.ord (algebraMap K[X] (RatFunc K) (gen v)) = if v = u then 1 else 0 := by
  classical
  have ne : u ≠ placeInfty K := by
    intro eq
    exact placeInfty_ne_ofHeightOneSpectrum K (spec hu)
      (eq.symm.trans (eq_ofHeightOneSpectrum_spec hu))
  rw [divisorEquation, add_apply, Finsupp.single_eq_of_ne ne, add_zero,
    Finsupp.single_apply, eq_comm (a := u) (b := v)]

open Classical in
theorem ord_gen_of_not_isFinite {u : Place K (RatFunc K)} (hu : ¬ IsFinite u)
    (v : Place K (RatFunc K)) :
    u.ord (algebraMap K[X] (RatFunc K) (gen v)) = -(v.deg : ℤ) + if v = u then 1 else 0 := by
  classical
  have inf := (eq_ofHeightOneSpectrum_or_eq_placeInfty u).resolve_left hu
  rw [divisorEquation, add_apply, ← inf, Finsupp.single_eq_same, add_comm,
    Finsupp.single_apply, eq_comm (a := u) (b := v)]

/-- Signed powers of the monic point equations. -/
def genFactor (D : Divisor K (RatFunc K)) (v : Place K (RatFunc K)) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (gen v)) ^ D v

theorem genFactor_ne_zero (D : Divisor K (RatFunc K)) (v : Place K (RatFunc K)) :
    genFactor D v ≠ 0 := zpow_ne_zero _ (algebraMap_gen_ne_zero v)

theorem principalCorrection [DecidableEq (RatFunc K)] (D : Divisor K (RatFunc K)) :
    D - Finsupp.single (placeInfty K) (Divisor.degree D) ∈ Divisor.principal := by
  classical
  refine Finsupp.induction_linear D ?_ ?_ ?_
  · rw [map_zero, Finsupp.single_zero, sub_zero]
    exact Divisor.principal.zero_mem
  · intro A B hA hB
    rw [map_add, Finsupp.single_add, add_sub_add_comm]
    exact Divisor.principal.add_mem hA hB
  intro v n
  refine Divisor.mem_principal.mpr ⟨_, zpow_ne_zero n (algebraMap_gen_ne_zero v), fun u => ?_⟩
  rw [sub_apply, Divisor.degree_single, u.ord_zpow, divisorEquation, add_apply]
  simp only [Finsupp.single_apply]
  split_ifs <;> ring

theorem isPrincipal_of_degree_eq_zero' (D : Divisor K (RatFunc K)) (hD : Divisor.degree D = 0) :
    D.IsPrincipal := by
  classical
  have h := principalCorrection D
  rw [hD, Finsupp.single_zero, sub_zero] at h
  exact Divisor.mem_principal.mp h

end AlgebraicCurve.RationalFunctionField.W2B

end

open _root_.AlgebraicCurve AlgebraicCurve in
theorem _root_.AlgebraicCurve.RationalFunctionField.isPrincipal_of_degree_eq_zero {K : Type*}
  [Field K] (D : Divisor K (RatFunc K)) (hD : Divisor.degree D = 0) : D.IsPrincipal :=
  AlgebraicCurve.RationalFunctionField.W2B.isPrincipal_of_degree_eq_zero' D hD
end AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_isPrincipal_of_degree_eq_zero
end ProofImplementation
