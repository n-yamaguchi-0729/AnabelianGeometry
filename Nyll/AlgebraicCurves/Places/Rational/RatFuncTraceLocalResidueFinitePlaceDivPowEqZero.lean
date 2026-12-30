/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Rational.Differentials
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Mathlib.Algebra.BigOperators.Field
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion
public import Nyll.AlgebraicCurves.Places.Completion
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Residues.TateTrace
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTraceCompletionCommute
public import Nyll.AlgebraicCurves.FunctionFields.NormTrace.CompletionTraceSumSeparable
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Differentials.CanonicalLocalResidueDataKResDifferentialCoeffDMulPowInvEqZero
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
import StacksFrontier.FieldTheory.RatFuncIntDegree
import Nyll.AlgebraicCurves.FunctionFields.NormTrace.PowerBasisTrace
import Nyll.AlgebraicCurves.Differentials.Residues.FibreResidueIdentityAlong
import Nyll.AlgebraicCurves.Places.Rational.RatFuncAlgEquivCongrRingEquivPlaceInftyEqPlaceOfPointZeroEq
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Ring

/-!
# Trace of a higher principal part

For the coordinate t = p(X), the fibre over zero is the single place of p.
Apply residue adjunction directly to dt, using the derivative as the change of
variable factor. The last power-basis coordinate gives the trace downstairs.
-/

@[expose] public section

section ProofImplementation

open Polynomial
open scoped Polynomial

namespace AlgebraicCurves.Places.Rational.Proofs
namespace FinitePlaceResidueTrace

noncomputable section

namespace AlgebraicCurve.P1Tower

open _root_.AlgebraicCurve _root_.AlgebraicCurve.RationalFunctionField
open RationalFunctionField_exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq.LMOB
  (ord_placeOfPoint_zero_X eq_placeOfPoint_of_ord_pos)
open RationalFunctionField_degree_eq_zero_of_forall_eq_ord_algebraMap
open AlgebraicCurve.RationalFunctionField.WFj

variable (K : Type*) [Field K] (p : K[X])

/-- Evaluate at the image of the polynomial in its fraction field. -/
def substPoly : K[X] →ₐ[K] RatFunc K :=
  (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp (aeval p)

theorem substPoly_apply (q : K[X]) :
    substPoly K p q = algebraMap K[X] (RatFunc K) (q.comp p) := by
  rw [comp_eq_aeval]
  rfl

variable {p} in
theorem substPoly_ne_zero (hp : 0 < p.natDegree) {q : K[X]} (hq : q ≠ 0) : substPoly K p q ≠ 0 := by
  rw [substPoly_apply]
  apply RatFunc.algebraMap_ne_zero
  intro eq
  obtain ⟨_, constant⟩ := (comp_eq_zero_iff.mp eq).resolve_left hq
  rw [constant, natDegree_C] at hp
  exact lt_irrefl _ hp

/-- The embedding of the base function field given by t ↦ p(X). -/
def subst (hp : 0 < p.natDegree) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (substPoly K p) fun _ h =>
    mem_nonZeroDivisors_of_ne_zero (substPoly_ne_zero K hp (nonZeroDivisors.ne_zero h))

theorem subst_algebraMap (hp : 0 < p.natDegree) (q : K[X]) :
    subst K p hp (algebraMap K[X] (RatFunc K) q) = algebraMap K[X] (RatFunc K) (q.comp p) := by
  have eq := RatFunc.liftAlgHom_apply_div (substPoly K p)
    (fun _ h => mem_nonZeroDivisors_of_ne_zero
      (substPoly_ne_zero K hp (nonZeroDivisors.ne_zero h))) q 1
  rw [map_one, div_one, map_one, div_one, substPoly_apply] at eq
  exact eq

/-- Target copy, distinguished so that the scalar action can use substitution. -/
def Kx (_hp : 0 < p.natDegree) : Type _ := RatFunc K

variable (hp : 0 < p.natDegree)

scoped instance : Field (Kx K p hp) := inferInstanceAs (Field (RatFunc K))
scoped instance : Algebra K (Kx K p hp) := inferInstanceAs (Algebra K (RatFunc K))
scoped instance : DecidableEq (Kx K p hp) := Classical.decEq _

/-- Identify rational functions on the target with their original expressions. -/
def toKx : RatFunc K ≃ₐ[K] Kx K p hp := AlgEquiv.refl

scoped instance algebraKx : Algebra (RatFunc K) (Kx K p hp) :=
  ((toKx K p hp).toRingHom.comp (subst K p hp).toRingHom).toAlgebra

theorem algebraMap_Kx_apply (f : RatFunc K) :
    algebraMap (RatFunc K) (Kx K p hp) f = toKx K p hp (subst K p hp f) := rfl

scoped instance : IsScalarTower K (RatFunc K) (Kx K p hp) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    (((toKx K p hp).toAlgHom.comp (subst K p hp)).commutes a).symm

theorem subst_X : subst K p hp (RatFunc.X : RatFunc K) = algebraMap K[X] (RatFunc K) p := by
  simpa only [RatFunc.algebraMap_X, X_comp] using subst_algebraMap K p hp X

theorem aeval_ratFuncX (q : K[X]) : aeval (RatFunc.X : RatFunc K) q = algebraMap K[X] (RatFunc K) q
  := RatFunc.aeval_X_left_eq_algebraMap q

/-- The coordinate upstairs. -/
def gen : Kx K p hp := RatFunc.X

/-- The equation p(X) = t over the base function field. -/
def minP : (RatFunc K)[X] := p.map (algebraMap K (RatFunc K)) - C (RatFunc.X : RatFunc K)

include hp in
theorem natDegree_minP : (minP K p).natDegree = p.natDegree := by
  have smaller : (C (RatFunc.X : RatFunc K)).natDegree <
      (p.map (algebraMap K (RatFunc K))).natDegree := by
    simpa only [natDegree_C, natDegree_map] using hp
  exact (natDegree_sub_eq_left_of_natDegree_lt smaller).trans (natDegree_map _)

theorem aeval_gen_map (q : K[X]) :
    aeval (gen K p hp) (q.map (algebraMap K (RatFunc K))) = toKx K p hp (algebraMap K[X] (RatFunc
      K) q) := by
  rw [aeval_map_algebraMap]
  exact RatFunc.aeval_X_left_eq_algebraMap q

private theorem coordinate :
    algebraMap (RatFunc K) (Kx K p hp) RatFunc.X = aeval (gen K p hp) p := by
  rw [algebraMap_Kx_apply, subst_X, ← aeval_gen_map, aeval_map_algebraMap]

theorem aeval_gen_minP : aeval (gen K p hp) (minP K p) = 0 := by
  unfold minP
  rw [map_sub, aeval_C, aeval_map_algebraMap, coordinate, sub_self]

include hp in
theorem monic_minP (hmon : p.Monic) : (minP K p).Monic := by
  unfold minP
  apply (hmon.map _).sub_of_left
  rw [degree_C RatFunc.X_ne_zero, degree_map, degree_eq_natDegree hmon.ne_zero]
  exact_mod_cast hp

theorem integralCoordinate : IsIntegral (RatFunc K) (gen K p hp) := by
  apply IsAlgebraic.isIntegral
  refine ⟨minP K p, ?_, aeval_gen_minP K p hp⟩
  intro eq
  have degree := natDegree_minP K p hp
  rw [eq, natDegree_zero] at degree
  exact hp.ne degree

theorem isIntegral_gen (_hmon : p.Monic) : IsIntegral (RatFunc K) (gen K p hp) :=
  integralCoordinate K p hp

include hp in
theorem minP_ne_zero (_hmon : p.Monic) : minP K p ≠ 0 :=
  fun eq => hp.ne (by rw [← natDegree_minP K p hp, eq, natDegree_zero])

theorem toKx_algebraMap_mem_adjoin (q : K[X]) :
    toKx K p hp (algebraMap K[X] (RatFunc K) q) ∈ IntermediateField.adjoin (RatFunc K) {gen K p hp}
      := by
  apply IntermediateField.algebra_adjoin_le_adjoin
  rw [← aeval_gen_map]
  exact aeval_mem_adjoin_singleton _ _

theorem adjoin_gen_eq_top : IntermediateField.adjoin (RatFunc K) {gen K p hp} = ⊤ := by
  apply top_unique
  intro f _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) (show RatFunc K from f)
  exact div_mem (toKx_algebraMap_mem_adjoin K p hp a) (toKx_algebraMap_mem_adjoin K p hp b)

private theorem finiteSubstitution : FiniteDimensional (RatFunc K) (Kx K p hp) := by
  let e := (IntermediateField.equivOfEq (adjoin_gen_eq_top K p hp)).trans
    IntermediateField.topEquiv
  have := IntermediateField.adjoin.finiteDimensional (integralCoordinate K p hp)
  exact e.toLinearEquiv.finiteDimensional

theorem finiteDimensional_Kx (_hmon : p.Monic) : FiniteDimensional (RatFunc K) (Kx K p hp) := by
  exact finiteSubstitution K p hp

theorem isIntegral_Kx (_hmon : p.Monic) : Algebra.IsIntegral (RatFunc K) (Kx K p hp) :=
  have := finiteSubstitution K p hp
  Algebra.IsIntegral.of_finite (RatFunc K) (Kx K p hp)

theorem derivative_minP : derivative (minP K p) = (derivative p).map (algebraMap K (RatFunc K)) :=
  by simp only [minP, derivative_sub, derivative_map, derivative_C, sub_zero]

theorem transcendental_ratFuncX : Transcendental K (RatFunc.X : RatFunc K) := by
  exact RatFunc.transcendental_X

include hp in
theorem separable_minP (hsep : p.Separable) : (minP K p).Separable := by
  let A := AlgebraicClosure (RatFunc K)
  have nz : derivative p ≠ 0 := by
    intro zero
    have cop : IsCoprime p (derivative p) := hsep
    rw [zero] at cop
    exact hp.ne (natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp cop)).symm
  rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (RatFunc K) A]
  intro x
  by_cases root : aeval x (derivative (minP K p)) = 0
  · left
    rw [derivative_minP, aeval_map_algebraMap] at root
    have integral : IsIntegral K x := (show IsAlgebraic K x from ⟨_, nz, root⟩).isIntegral
    have image : IsIntegral K (aeval x p) :=
      IsIntegral.of_mem_of_fg _ integral.fg_adjoin_singleton _
      (aeval_mem_adjoin_singleton K _)
    intro eq
    rw [minP, map_sub, aeval_map_algebraMap, aeval_C, sub_eq_zero] at eq
    rw [eq] at image
    exact RatFunc.transcendental_X
      ((isIntegral_algebraMap_iff (R := K) (A := RatFunc K) (B := A)).mp image).isAlgebraic
  · exact Or.inr root

theorem isSeparable_gen (hsep : p.Separable) : IsSeparable (RatFunc K) (gen K p hp) :=
  Polynomial.Separable.of_dvd (separable_minP K p hp hsep)
    (minpoly.dvd (RatFunc K) _ (aeval_gen_minP K p hp))

theorem isSeparable_Kx (hmon : p.Monic) (hsep : p.Separable) :
    Algebra.IsSeparable (RatFunc K) (Kx K p hp) := by
  have := finiteDimensional_Kx K p hp hmon
  let e := (IntermediateField.equivOfEq (adjoin_gen_eq_top K p hp)).trans
    IntermediateField.topEquiv
  have : Algebra.IsSeparable (RatFunc K) (IntermediateField.adjoin (RatFunc K) {gen K p hp}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).mpr
      (isSeparable_gen K p hp hsep)
  exact Algebra.IsSeparable.of_algHom (RatFunc K) _ e.symm.toAlgHom

scoped instance hasPrincipalDivisors_Kx : HasPrincipalDivisors K (Kx K p hp) :=
  RationalFunctionField.hasPrincipalDivisors K

variable {p} in
theorem ord_finitePlace_pos_iff_dvd {q : K[X]} (hirr : Irreducible q) {a : K[X]} (ha : a ≠ 0) :
    0 < (finitePlace K hirr).ord (algebraMap K[X] (RatFunc K) a) ↔ q ∣ a := by
  have mem := algebraMap_mem_ofHeightOneSpectrum K (heightOneSpectrumOfIrreducible K hirr) a
  exact (lt_iff_le_and_ne.trans (and_iff_right
    ((finitePlace K hirr).ord_nonneg_of_mem mem))).trans
    (ne_comm.trans (ord_finitePlace_ne_zero_iff K hirr ha))

variable {p} in
theorem ord_finitePlace_eq_zero_iff_not_dvd {q : K[X]} (hirr : Irreducible q) {a : K[X]} (ha : a ≠
  0) :
    (finitePlace K hirr).ord (algebraMap K[X] (RatFunc K) a) = 0 ↔ ¬ q ∣ a := by
  exact not_ne_iff.symm.trans (not_congr (ord_finitePlace_ne_zero_iff K hirr ha))

include hp in
theorem not_isUnit_p : ¬ IsUnit p :=
  fun h => hp.ne (natDegree_eq_zero_of_isUnit h).symm

scoped instance instFiniteResiduePlaceKx (w : Place K (Kx K p hp)) :
    w.FiniteResidue := by
  have : IsCurveOver K (Kx K p hp) := AlgebraicCurve.instIsCurveOverRatFunc K
  exact IsCurveOver.instFiniteResidue w

variable {p} in
theorem eq_finitePlace_of_ord_pos (hirr : Irreducible p)
    {w' : Place K (RatFunc K)} (h : 0 < w'.ord (algebraMap K[X] (RatFunc K) p)) :
    w' = finitePlace K hirr := by
  classical
  by_contra away
  rw [← single_add_single_apply_eq_ord (placeInfty_ne_ofHeightOneSpectrum K) hirr,
    add_apply, Finsupp.single_eq_of_ne away, zero_add] at h
  by_cases inf : w' = placeInfty K
  · rw [inf, Finsupp.single_eq_same] at h
    exact (not_lt_of_ge (neg_nonpos.mpr (Int.natCast_nonneg _))) h
  · rw [Finsupp.single_eq_of_ne inf] at h
    exact lt_irrefl _ h

private theorem order_coordinate (hirr : Irreducible p) :
    (show Place K (Kx K p hp) from finitePlace K hirr).ord
      (algebraMap (RatFunc K) (Kx K p hp) RatFunc.X) = 1 := by
  rw [algebraMap_Kx_apply, subst_X]
  exact ord_ofHeightOneSpectrum_of_span _ hirr.ne_zero
    (heightOneSpectrumOfIrreducible_asIdeal K hirr)

theorem restrict_finitePlace (hirr : Irreducible p) [Algebra.IsIntegral (RatFunc K) (Kx K p hp)] :
    Place.restrict (RatFunc K) (show Place K (Kx K p hp) from finitePlace K hirr) = placeOfPoint K
      0 := by
  apply eq_placeOfPoint_of_ord_pos
  rw [map_zero, sub_zero]
  have eq := order_coordinate K p hp hirr
  rw [Place.ord_restrict] at eq
  by_contra! nonpos
  let w : Place K (Kx K p hp) := finitePlace K hirr
  have le := mul_nonpos_of_nonneg_of_nonpos
    (Int.natCast_nonneg (w.ramificationIndex (RatFunc K))) nonpos
  rw [eq] at le
  omega

theorem ord_finitePlace_subst (hirr : Irreducible p) (f : RatFunc K) :
    (finitePlace K hirr).ord (subst K p hp f)
      = (placeOfPoint K 0).ord f * (finitePlace K hirr).ord (algebraMap K[X] (RatFunc K) p) := by
  have := finiteSubstitution K p hp
  let w : Place K (Kx K p hp) := finitePlace K hirr
  have scale := w.ord_restrict (F := RatFunc K) f
  have one := order_coordinate K p hp hirr
  rw [Place.ord_restrict, restrict_finitePlace, ord_placeOfPoint_zero_X, mul_one] at one
  rw [restrict_finitePlace K p hp hirr, one, one_mul] at scale
  rw [show (finitePlace K hirr).ord (algebraMap K[X] (RatFunc K) p) = 1 from
    ord_ofHeightOneSpectrum_of_span _ hirr.ne_zero (heightOneSpectrumOfIrreducible_asIdeal K hirr),
    mul_one]
  exact scale

theorem ord_finitePlace_subst_algebraMap (hirr : Irreducible p) {q : K[X]} (hq : q ≠ 0) :
    (finitePlace K hirr).ord (subst K p hp (algebraMap K[X] (RatFunc K) q))
      = (Polynomial.rootMultiplicity 0 q : ℤ)
        * (finitePlace K hirr).ord (algebraMap K[X] (RatFunc K) p) := by
  rw [ord_finitePlace_subst K p hp hirr, ord_placeOfPoint_algebraMap _ hq]

theorem finitePlace_mem_fiber (hirr : Irreducible p) [Algebra.IsIntegral (RatFunc K) (Kx K p hp)] :
    (show Place K (Kx K p hp) from finitePlace K hirr) ∈ (placeOfPoint K 0).fiber (Kx K p hp) :=
  Place.mem_fiber.mpr (restrict_finitePlace K p hp hirr)

theorem fiber_placeOfPoint_zero (hirr : Irreducible p)
    [Algebra.IsIntegral (RatFunc K) (Kx K p hp)] :
    (placeOfPoint K 0).fiber (Kx K p hp) = {(show Place K (Kx K p hp) from finitePlace K hirr)} :=
      by
  classical
  apply Finset.ext
  intro w
  rw [Finset.mem_singleton, Place.mem_fiber]
  refine ⟨fun eq => ?_, fun h => h.symm ▸ restrict_finitePlace K p hp hirr⟩
  apply eq_finitePlace_of_ord_pos K hirr
  have pos : 0 < w.ord (algebraMap (RatFunc K) (Kx K p hp) RatFunc.X) := by
    rw [Place.ord_restrict, eq, ord_placeOfPoint_zero_X, mul_one]
    exact_mod_cast w.ramificationIndex_pos (F := RatFunc K)
  rw [algebraMap_Kx_apply, subst_X] at pos
  exact pos

theorem ord_placeInfty_subst [DecidableEq (RatFunc K)] (f : RatFunc K) :
    (placeInfty K).ord (subst K p hp f) = (p.natDegree : ℤ) * (placeInfty K).ord f := by
  have := finiteSubstitution K p hp
  let w : Place K (Kx K p hp) := placeInfty K
  have np : p ≠ 0 := fun h => hp.ne (by rw [h, natDegree_zero])
  have scale : (w.ramificationIndex (RatFunc K) : ℤ) *
      (w.restrict (RatFunc K)).ord RatFunc.X = -(p.natDegree : ℤ) := by
    rw [← w.ord_restrict, algebraMap_Kx_apply, subst_X]
    exact ord_placeInfty_algebraMap np
  have below : w.restrict (RatFunc K) = placeInfty K := by
    apply eq_placeInfty_of_ord_X_neg
    by_contra! nonneg
    have bound := mul_nonneg (Int.natCast_nonneg (w.ramificationIndex (RatFunc K))) nonneg
    rw [scale] at bound
    omega
  rw [below, ord_placeInfty_X, mul_neg_one, neg_inj] at scale
  change w.ord (algebraMap (RatFunc K) (Kx K p hp) f) = _
  rw [Place.ord_restrict, below, scale]

theorem ord_placeInfty_subst_algebraMap [DecidableEq (RatFunc K)] {q : K[X]} (_hq : q ≠ 0) :
    (placeInfty K).ord (subst K p hp (algebraMap K[X] (RatFunc K) q))
      = (p.natDegree : ℤ) * (placeInfty K).ord (algebraMap K[X] (RatFunc K) q) := by
  exact ord_placeInfty_subst K p hp _

theorem ord_sum_of_injOn {F : Type*} [Field F] [Algebra K F] (v : Place K F) {ι : Type*} (s :
  Finset ι)
    (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) (hinj : Set.InjOn (fun i => v.ord (f i)) s) (hs :
      s.Nonempty) :
    (∑ i ∈ s, f i) ≠ 0 ∧ v.ord (∑ i ∈ s, f i) = s.inf' hs (fun i => v.ord (f i)) := by
  classical
  obtain ⟨i, hi, eq⟩ := Finset.exists_mem_eq_inf' hs (fun j => v.ord (f j))
  have large : v.adicValuation (∑ j ∈ s, f j) = v.adicValuation (f i) := by
    apply v.adicValuation.map_sum_eq_of_lt hi
    intro j hj
    obtain ⟨mem, ne⟩ := Finset.mem_sdiff.mp hj
    rw [v.adicValuation_eq_exp_neg_ord (hf j mem), v.adicValuation_eq_exp_neg_ord (hf i hi),
      WithZero.exp_lt_exp, neg_lt_neg_iff]
    apply lt_of_le_of_ne
    · rw [← eq]
      exact Finset.inf'_le _ mem
    · intro same
      exact ne (Finset.mem_singleton.mpr (hinj mem hi same.symm))
  constructor
  · intro zero
    rw [zero, map_zero] at large
    exact v.adicValuation_ne_zero (hf i hi) large.symm
  · rw [eq, Place.ord, large] ; rfl

theorem linearIndependent_pow_gen :
    LinearIndependent (RatFunc K) (fun i : Fin p.natDegree => gen K p hp ^ (i : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a sum i
  by_contra hi
  let T (j : Fin p.natDegree) : RatFunc K := subst K p hp (a j) * RatFunc.X ^ j.val
  change ∑ j, T j = 0 at sum
  let S := Finset.univ.filter fun j => a j ≠ 0
  have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have nz (j) (hj : j ∈ S) : T j ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero (subst K p hp)).mpr (Finset.mem_filter.mp hj).2)
      (pow_ne_zero _ RatFunc.X_ne_zero)
  have order (j) (hj : j ∈ S) : (placeInfty K).ord (T j) =
      (p.natDegree : ℤ) * (placeInfty K).ord (a j) - j.val := by
    have nonzero := nz j hj
    unfold T at nonzero ⊢
    rw [Place.ord_mul _ (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero),
      ord_placeInfty_subst, ord_placeInfty (right_ne_zero_of_mul nonzero),
      Stacks.ratFunc_intDegree_pow, RatFunc.intDegree_X, mul_one, sub_eq_add_neg]
  have distinct : Set.InjOn (fun j => (placeInfty K).ord (T j)) S := by
    intro j hj k hk eq
    change (placeInfty K).ord (T j) = (placeInfty K).ord (T k) at eq
    rw [order j hj, order k hk] at eq
    have residue := congrArg (fun n : ℤ => n % (p.natDegree : ℤ)) (congrArg Neg.neg eq)
    simp only [neg_sub, Int.sub_mul_emod_self_left] at residue
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast k.isLt)] at residue
    exact Fin.ext (by exact_mod_cast residue)
  apply (ord_sum_of_injOn K (placeInfty K) S T nz distinct ⟨i, mem⟩).1
  rw [← sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j hj out
  have zero : a j = 0 := by
    by_contra h
    exact out (Finset.mem_filter.mpr ⟨hj, h⟩)
  unfold T
  rw [zero, map_zero, zero_mul]

theorem natDegree_le_finrank (_hmon : p.Monic) :
    p.natDegree ≤ Module.finrank (RatFunc K) (Kx K p hp) := by
  have := finiteSubstitution K p hp
  exact (Fintype.card_fin p.natDegree).symm.le.trans
    (linearIndependent_pow_gen K p hp).fintype_card_le_finrank

/-- The power basis of the substitution extension generated by the rational function variable. -/
noncomputable def pbGen [DecidableEq (RatFunc K)] (_hmon : p.Monic) : PowerBasis (RatFunc K) (Kx K p
  hp) :=
  let e := (IntermediateField.equivOfEq (adjoin_gen_eq_top K p hp)).trans
    IntermediateField.topEquiv
  (IntermediateField.adjoin.powerBasis (integralCoordinate K p hp)).map e

theorem pbGen_gen [DecidableEq (RatFunc K)] (hmon : p.Monic) : (pbGen K p hp hmon).gen = gen K p hp
  := by
  rw [pbGen, PowerBasis.map_gen, IntermediateField.adjoin.powerBasis_gen]
  rfl

theorem minpoly_gen (hmon : p.Monic) :
    minpoly (RatFunc K) (gen K p hp) = minP K p := by
  classical
  have size : (minP K p).natDegree ≤ (minpoly (RatFunc K) (gen K p hp)).natDegree := by
    rw [natDegree_minP K p hp, ← pbGen_gen K p hp hmon, PowerBasis.natDegree_minpoly,
      ← PowerBasis.finrank]
    exact natDegree_le_finrank K p hp hmon
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (integralCoordinate K p hp)) (monic_minP K p hp hmon)
    (minpoly.dvd _ _ (aeval_gen_minP K p hp)) size).symm

theorem pbGen_dim [DecidableEq (RatFunc K)] (hmon : p.Monic) : (pbGen K p hp hmon).dim =
  p.natDegree := by
  rw [← PowerBasis.natDegree_minpoly, pbGen_gen, minpoly_gen K p hp hmon,
    natDegree_minP K p hp]

theorem aeval_gen_derivative_minpoly (hmon : p.Monic) :
    aeval (gen K p hp) (derivative (minpoly (RatFunc K) (gen K p hp)))
      = toKx K p hp (algebraMap K[X] (RatFunc K) (derivative p)) := by
  rw [minpoly_gen K p hp hmon, derivative_minP]
  exact aeval_gen_map K p hp _

theorem toKx_algebraMap_eq_sum {c : K[X]} (hc : c.natDegree < p.natDegree) :
    toKx K p hp (algebraMap K[X] (RatFunc K) c)
      = ∑ k ∈ Finset.range p.natDegree, algebraMap K (RatFunc K) (c.coeff k) • gen K p hp ^ k := by
  have expansion := Polynomial.aeval_eq_sum_range'
    (x := gen K p hp) (show (c.map (algebraMap K (RatFunc K))).natDegree < p.natDegree by
      rwa [natDegree_map])
  rw [aeval_gen_map] at expansion
  simpa only [coeff_map] using expansion

theorem trace_mul_inv_derivative (hmon : p.Monic) (hsep : p.Separable)
    {c : K[X]} (hc : c.natDegree < p.natDegree) :
    Algebra.trace (RatFunc K) (Kx K p hp)
      (toKx K p hp (algebraMap K[X] (RatFunc K) c)
        * (toKx K p hp (algebraMap K[X] (RatFunc K) (derivative p)))⁻¹)
      = algebraMap K (RatFunc K) (c.coeff (p.natDegree - 1)) := by
  classical
  have := finiteSubstitution K p hp
  have := isSeparable_Kx K p hp hmon hsep
  have trace := (pbGen K p hp hmon).trace_aeval_div_derivative
    (c := c.map (algebraMap K (RatFunc K))) (by rw [natDegree_map, pbGen_dim]; exact hc)
  rw [pbGen_gen, pbGen_dim, aeval_gen_map, aeval_gen_derivative_minpoly K p hp hmon,
    coeff_map, div_eq_mul_inv] at trace
  exact trace

end AlgebraicCurve.P1Tower

end

namespace AlgebraicCurve
open _root_.AlgebraicCurve

namespace P1Tower

open _root_.Polynomial
open _root_.AlgebraicCurve.RationalFunctionField
open _root_.KaehlerDifferential
open RationalFunctionField_exists_algEquiv_congrRingEquiv_placeInfty_eq_placeOfPoint_zero_eq.LMOB
  (ord_placeOfPoint_zero_X)

variable (K : Type*) [Field K] [PerfectField K] [DecidableEq (RatFunc K)]
  [IsCurveOver K (RatFunc K)]
  [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]
  (p : K[X]) (hp : 0 < p.natDegree)

scoped instance isCurveOver_Kx : IsCurveOver K (Kx K p hp) := ‹IsCurveOver K (RatFunc K)›
scoped instance nontrivialKaehler_Kx : Nontrivial Ω[(Kx K p hp)⁄K] := ‹Nontrivial Ω[(RatFunc K)⁄K]›
scoped instance dCoordGenerates_Kx (w : Place K (Kx K p hp)) : w.DCoordGenerates :=
  ‹∀ v : Place K (RatFunc K), v.DCoordGenerates› w


open Place.CanonicalLocalResidueDataK in
omit [DecidableEq (RatFunc K)] in
private theorem noResidueAtOrigin {m : ℕ} (hm : 2 ≤ m) (c : K) :
    let v := placeOfPoint K (0 : K)
    let x : RatFunc K := RatFunc.X
    v.localResidue ((x ^ m)⁻¹ * algebraMap K (RatFunc K) c *
      v.differentialCoeff (D K (RatFunc K) x)) = 0 := by
  intro v x
  have rational : v.IsRational := v.isRational_iff_deg_eq_one.mpr (deg_placeOfPoint K 0)
  have coordinate : v.ord x = 1 := ord_placeOfPoint_zero_X
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have zero := res_differentialCoeff_D_mul_pow_inv_eq_zero_of_surjective_algebraMap
    v rational (fun _ h => differentialCoeff_D_mem v h)
    (HasCanonicalLocalResidueKStar.dataKStar v) coordinate (n := n) (by omega)
  rw [mul_comm _ (v.differentialCoeff _), ← mul_assoc, mul_comm _ (algebraMap K (RatFunc K) c),
    ← Algebra.smul_def, map_smul]
  exact (congrArg (fun r : v.ResidueField => c • r) zero).trans (smul_zero _)

include hp in
omit [DecidableEq (RatFunc K)] in
theorem trace_localResidue_finitePlace_div_pow_eq_zero
    (hmon : p.Monic) (hirr : Irreducible p) {c : K[X]} (hc : c.degree < p.degree) {m : ℕ} (hm : 2 ≤
      m) :
    Algebra.trace K (finitePlace K hirr).ResidueField
        ((finitePlace K hirr).localResidue
          (algebraMap K[X] (RatFunc K) c / algebraMap K[X] (RatFunc K) p ^ m
            * (finitePlace K hirr).differentialCoeff
                (KaehlerDifferential.D K (RatFunc K) (RatFunc.X : RatFunc K)))) = 0 := by
  classical
  let E := RatFunc K
  let F := Kx K p hp
  let x : E := RatFunc.X
  let y := gen K p hp
  let v := placeOfPoint K (0 : K)
  let w : Place K F := finitePlace K hirr
  have sep := PerfectField.separable_of_irreducible hirr
  have := finiteSubstitution K p hp
  have := isIntegral_Kx K p hp hmon
  have := isSeparable_Kx K p hp hmon sep
  have : HasPrincipalDivisors K E := RationalFunctionField.hasPrincipalDivisors K
  let d : F := toKx K p hp (algebraMap K[X] E (derivative p))
  let a : F := toKx K p hp (algebraMap K[X] E c)
  let g : F := ((x ^ m)⁻¹ : E) • (a * d⁻¹)
  have dn : d ≠ 0 := by
    have ne := (isSeparable_gen K p hp sep).aeval_derivative_ne_zero
      (minpoly.aeval (RatFunc K) (gen K p hp))
    rw [aeval_gen_derivative_minpoly K p hp hmon] at ne
    exact ne
  have pull : kaehlerPullback K F E (D K E x) = d • D K F y := by
    change KaehlerDifferential.map K K E F (D K E x) = _
    rw [KaehlerDifferential.map_D, coordinate K p hp, Derivation.map_aeval]
    rw [show d = aeval y (derivative p) from (RatFunc.aeval_X_left_eq_algebraMap _).symm]
  have scale : g * w.differentialCoeff (d • D K F y) =
      toKx K p hp (algebraMap K[X] E c / algebraMap K[X] E p ^ m) *
        w.differentialCoeff (D K F y) := by
    unfold g
    rw [w.differentialCoeff_smul, Algebra.smul_def, map_inv₀, map_pow,
      algebraMap_Kx_apply, subst_X, map_div₀, map_pow, div_eq_mul_inv]
    rw [← mul_assoc, mul_assoc _ (a * d⁻¹) d, mul_assoc a, inv_mul_cancel₀ dn, mul_one,
      mul_comm _ a]
  have deg : c.natDegree < p.natDegree := by
    by_cases zero : c = 0
    · rwa [zero, natDegree_zero]
    exact natDegree_lt_natDegree zero hc
  have down : Algebra.trace E F g =
      (x ^ m)⁻¹ * algebraMap K E (c.coeff (p.natDegree - 1)) := by
    unfold g
    rw [map_smul, smul_eq_mul, trace_mul_inv_derivative K p hp hmon sep deg]
  have adjoint := residueAdjunction_of_completion_trace
    (residueTraceCompletionCommute (K := K) (E := E) (F := F))
    (completionTraceSum_of_isSeparable (K := K) (E := E) (F := F))
  have identity := adjoint v (D K E x) g
  have fiber : v.fiber F = {w} := fiber_placeOfPoint_zero K p hp hirr
  dsimp only at identity
  rw [fiber, Finset.sum_singleton, pull, down] at identity
  simp only [kaehlerResidueTerm, diagonalHom_apply] at identity
  rw [scale, noResidueAtOrigin K hm, map_zero] at identity
  exact identity

end P1Tower

end AlgebraicCurve

open _root_.Polynomial Polynomial in
theorem _root_.AlgebraicCurve.RationalFunctionField.trace_localResidue_finitePlace_div_pow_eq_zero
    (K : Type*) [Field K] [PerfectField K]
    [AlgebraicCurve.IsCurveOver K (RatFunc K)]
    [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]
    {p c : K[X]} (hmon : p.Monic) (hp : Irreducible p) (hc : c.degree < p.degree) {m : ℕ} (hm : 2 ≤
      m) :
    Algebra.trace K (AlgebraicCurve.RationalFunctionField.finitePlace K hp).ResidueField
        ((AlgebraicCurve.RationalFunctionField.finitePlace K hp).localResidue
          (algebraMap K[X] (RatFunc K) c / algebraMap K[X] (RatFunc K) p ^ m
            * (AlgebraicCurve.RationalFunctionField.finitePlace K hp).differentialCoeff
                (KaehlerDifferential.D K (RatFunc K) (RatFunc.X : RatFunc K)))) = 0 := by
  exact AlgebraicCurve.P1Tower.trace_localResidue_finitePlace_div_pow_eq_zero
    K p hp.natDegree_pos hmon hp hc hm

end FinitePlaceResidueTrace
end AlgebraicCurves.Places.Rational.Proofs
end ProofImplementation
