/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Places.Rational.Differentials
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Minpoly.MinpolyDiv
public import Mathlib.RingTheory.Trace.Quotient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega
import Nyll.AlgebraicCurves.FunctionFields.NormTrace.PowerBasisTrace
import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd
import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! # The weighted logarithmic differential on the rational line

Multiply a differential by the chosen uniformizer before reducing. For dX/X at
infinity the resulting value is −1. At a finite prime p, using dp/p instead
shows that the reduced multiplier of dX/p is inverse to the derivative of p.
-/

@[expose] public section

namespace AlgebraicCurves.Differentials.Residues.Proofs.RationalSimplePoles.AlgebraicCurve

open _root_.AlgebraicCurve _root_.AlgebraicCurve.RationalFunctionField
open Polynomial KaehlerDifferential IsLocalRing

variable (K : Type*) [Field K]

/-- Differential of the rational coordinate. -/
noncomputable abbrev dX : Ω[(RatFunc K)⁄K] := D K (RatFunc K) RatFunc.X

/-- A single fraction in a principal part expansion. -/
noncomputable abbrev p1PrincipalPartAtom (p c : K[X]) (m : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) c / (algebraMap K[X] (RatFunc K) p) ^ m

theorem D_algebraMap_polynomial (q : K[X]) :
    D K (RatFunc K) (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) q.derivative • dX K := by
  simp only [← RatFunc.aeval_X_left_eq_algebraMap, Derivation.map_aeval, dX]

theorem span_dX_eq_top : Submodule.span (RatFunc K) {dX K} = ⊤ := by
  let S := Submodule.span (RatFunc K) {dX K}
  have poly (p : K[X]) : D K (RatFunc K) (algebraMap K[X] (RatFunc K) p) ∈ S :=
    Submodule.mem_span_singleton.mpr ⟨_, (D_algebraMap_polynomial K p).symm⟩
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  induction x using RatFunc.induction_on with
  | f p q _ =>
    rw [Derivation.leibniz_div]
    exact S.smul_mem _ (S.sub_mem (S.smul_mem _ (poly p)) (S.smul_mem _ (poly q)))

theorem dX_ne_zero [Nontrivial Ω[(RatFunc K)⁄K]] : dX K ≠ 0 := by
  intro zero
  have eq := span_dX_eq_top K
  rw [zero, Submodule.span_zero_singleton] at eq
  exact bot_ne_top eq

section Infinity

variable [DecidableEq (RatFunc K)]

variable {K} in
theorem finitePlace_ne_placeInfty
    {p : K[X]} (hp : Irreducible p) : finitePlace K hp ≠ placeInfty K :=
  Ne.symm (placeInfty_ne_ofHeightOneSpectrum K (heightOneSpectrumOfIrreducible K hp))

theorem ord_placeInfty_p1PrincipalPartAtom {p : K[X]} (hp : p ≠ 0)
    {c : K[X]} (hc : c ≠ 0) (m : ℕ) :
    (placeInfty K).ord (p1PrincipalPartAtom K p c m) =
      (m : ℤ) * p.natDegree - c.natDegree := by
  let v := placeInfty K
  have order : v.ord ((algebraMap K[X] (RatFunc K) p) ^ m) = (m : ℤ) * -(p.natDegree : ℤ) := by
    simpa only [zpow_natCast, ord_placeInfty_algebraMap hp] using
      (placeInfty K).ord_zpow (algebraMap K[X] (RatFunc K) p) (m : ℤ)
  rw [p1PrincipalPartAtom, div_eq_mul_inv, v.ord_mul (RatFunc.algebraMap_ne_zero hc)
    (inv_ne_zero (pow_ne_zero m (RatFunc.algebraMap_ne_zero hp))),
    v.ord_inv, order, ord_placeInfty_algebraMap hc]
  ring

private theorem topCoefficient {p c : K[X]} (hp : Irreducible p) (hmon : p.Monic)
    (hc : c.degree < p.degree) :
    (placeInfty K).HasValue (RatFunc.X * p1PrincipalPartAtom K p c 1)
      (c.coeff (p.natDegree - 1)) := by
  let b := c.coeff (p.natDegree - 1)
  let r := X * c - C b * p
  have split : RatFunc.X * p1PrincipalPartAtom K p c 1 - algebraMap K (RatFunc K) b =
      p1PrincipalPartAtom K p r 1 := by
    simp only [p1PrincipalPartAtom, r, map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C, pow_one]
    field_simp [RatFunc.algebraMap_ne_zero hp.ne_zero]
  rw [Place.hasValue_iff_vanishesAt_sub, split, Place.vanishesAt_iff]
  by_cases zero : r = 0
  · left
    rw [zero, p1PrincipalPartAtom, map_zero, zero_div]
  right
  have low : r.natDegree < p.natDegree := by
    by_contra! high
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero
      (ne_of_gt (hp.natDegree_pos.trans_le high))
    change r.natDegree = i + 1 at hi
    have top : r.coeff (i + 1) ≠ 0 := by
      rw [← hi]
      exact leadingCoeff_ne_zero.mpr zero
    apply top
    rw [show r = X * c - C b * p from rfl, coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases high.eq_or_lt with same | smaller
    · have e := same.trans hi
      rw [← e, hmon.coeff_natDegree, mul_one, sub_eq_zero]
      unfold b
      rw [e, Nat.add_sub_cancel]
    · have hci := (natDegree_lt_natDegree (show c ≠ 0 from by
          intro z
          have h : b = 0 := by simp only [b, z, coeff_zero]
          exact zero (by simp only [r, z, h, map_zero, mul_zero, zero_mul, sub_zero])) hc)
      rw [coeff_eq_zero_of_natDegree_lt (show c.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show p.natDegree < i + 1 by omega), mul_zero, sub_zero]
  rw [ord_placeInfty_p1PrincipalPartAtom K hp.ne_zero zero, Nat.cast_one, one_mul]
  omega

end Infinity

variable [PerfectField K]

private theorem logarithmic (v : Place K (RatFunc K)) {t : RatFunc K} (ht : t ≠ 0) :
    v.HasValue (v.uniformizer * v.differentialCoeff (D K (RatFunc K) t) / t) (v.ord t : K) := by
  have : FiniteDimensional (IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)))
    (RatFunc K) := by
    rw [RatFunc.adjoin_X]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  exact Place.mul_diffCoeff_D_div_hasValue_intCast_ord RatFunc.X v v.ord_uniformizer ht

variable [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]]

omit [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]] in
private theorem infinityLog [DecidableEq (RatFunc K)] :
    let v := placeInfty K
    v.HasValue (v.uniformizer * v.differentialCoeff (dX K) / RatFunc.X) (-1) := by
  simpa only [ord_placeInfty_X, Int.cast_neg, Int.cast_one] using
    logarithmic K (placeInfty K) RatFunc.X_ne_zero

theorem ordDifferential_dX_placeInfty_of_perfectField [DecidableEq (RatFunc K)] :
    (placeInfty K).ordDifferential (dX K) = -2 := by
  let v := placeInfty K
  have h := (infinityLog K).ord_eq_zero (neg_ne_zero.mpr one_ne_zero)
  have nz := v.differentialCoeff_ne_zero (dX_ne_zero K)
  rw [div_eq_mul_inv,
    v.ord_mul (mul_ne_zero v.uniformizer_ne_zero nz) (inv_ne_zero RatFunc.X_ne_zero),
    v.ord_mul v.uniformizer_ne_zero nz, v.ord_uniformizer, v.ord_inv, ord_placeInfty_X] at h
  change 1 + v.ord (v.differentialCoeff (dX K)) + -(-1) = 0 at h
  change v.ord (v.differentialCoeff (dX K)) = -2
  omega

omit [∀ v : Place K (RatFunc K), v.DCoordGenerates] [Nontrivial Ω[(RatFunc K)⁄K]] in
theorem infinityResidue [DecidableEq (RatFunc K)] {p c : K[X]} (hp : Irreducible p)
    (hmon : p.Monic) (hc : c.degree < p.degree) (R : (placeInfty K).LocalResidueData) :
    Algebra.trace K (placeInfty K).ResidueField
      (R.res (p1PrincipalPartAtom K p c 1 * (placeInfty K).differentialCoeff (dX K))) =
        -c.coeff (p.natDegree - 1) := by
  let v := placeInfty K
  have result := (infinityLog K).mul (topCoefficient K hp hmon hc)
  rw [← mul_assoc, div_mul_cancel₀ _ RatFunc.X_ne_zero,
    mul_assoc, mul_comm (v.differentialCoeff _), neg_one_mul] at result
  rw [R.res_simplePole _ result.mem, result.residue_eq, Algebra.trace_algebraMap,
    show Module.finrank K v.ResidueField = 1 from deg_placeInfty K, one_smul]

theorem p1DifferentialCoeffUnitFinite_dX_of_perfectField [DecidableEq (RatFunc K)]
    (v : Place K (RatFunc K)) (hv : v ≠ placeInfty K) :
    v.ord (v.differentialCoeff (dX K)) = 0 := by
  obtain ⟨w, hw⟩ := (eq_ofHeightOneSpectrum_or_eq_placeInfty v).resolve_right hv
  obtain ⟨p, hp, ideal⟩ := exists_irreducible_span K w
  let t := algebraMap K[X] (RatFunc K) p
  have nt : t ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have ot : v.ord t = 1 := by
    rw [hw]
    exact ord_ofHeightOneSpectrum_of_span w hp.ne_zero ideal
  have value := logarithmic K v nt
  rw [ot, Int.cast_one] at value
  have d : v.differentialCoeff (D K (RatFunc K) t) =
      algebraMap K[X] (RatFunc K) p.derivative * v.differentialCoeff (dX K) := by
    unfold t
    rw [D_algebraMap_polynomial, v.differentialCoeff_smul]
  have nz := value.ne_zero one_ne_zero
  rw [div_eq_mul_inv] at nz
  have du := left_ne_zero_of_mul nz
  have np := right_ne_zero_of_mul du
  have order := value.ord_eq_zero one_ne_zero
  rw [div_eq_mul_inv, v.ord_mul du (inv_ne_zero nt), v.ord_inv,
    v.ord_mul v.uniformizer_ne_zero np, v.ord_uniformizer, ot, d] at order
  rw [d] at np
  rw [v.ord_mul (left_ne_zero_of_mul np) (right_ne_zero_of_mul np)] at order
  have nonneg := v.ord_nonneg_of_mem (algebraMap_polynomial_mem_of_ne_placeInfty K hv p.derivative)
  have dx : 0 ≤ v.ord (v.differentialCoeff (dX K)) :=
    v.ord_nonneg_of_mem (differentialCoeff_D_mem v
      (v.integral_iff_order.mpr (ord_X_nonneg_of_ne_placeInfty K hv)))
  omega

theorem finiteResidue {p c : K[X]} (hp : Irreducible p)
    (R : (finitePlace K hp).LocalResidueData) :
    R.res (p1PrincipalPartAtom K p c 1 * (finitePlace K hp).differentialCoeff (dX K)) =
      residueOfHeightOneSpectrum K (heightOneSpectrumOfIrreducible K hp) c /
        residueOfHeightOneSpectrum K (heightOneSpectrumOfIrreducible K hp) p.derivative := by
  classical
  let w := heightOneSpectrumOfIrreducible K hp
  let v := finitePlace K hp
  let t := algebraMap K[X] (RatFunc K) p
  have nz : t ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have order : v.ord t = 1 :=
    ord_ofHeightOneSpectrum_of_span w hp.ne_zero (heightOneSpectrumOfIrreducible_asIdeal K hp)
  have δ : v.differentialCoeff (dX K) ∈ v.toValuationSubring :=
    differentialCoeff_D_mem v (v.integral_iff_order.mpr
      (ord_X_nonneg_of_ne_placeInfty K (finitePlace_ne_placeInfty hp)))
  have ratio : v.uniformizer / t ∈ v.toValuationSubring := by
    rw [v.integral_iff_order, div_eq_mul_inv, v.ord_mul v.uniformizer_ne_zero (inv_ne_zero nz),
      v.ord_inv, order, v.ord_uniformizer]
    norm_num
  let z : v.toValuationSubring :=
    ⟨v.uniformizer / t * v.differentialCoeff (dX K), mul_mem ratio δ⟩
  let P : K[X] →+* v.toValuationSubring := polynomialAtPrime K w
  let red := residue v.toValuationSubring
  have inverse : red z * red (P p.derivative) = 1 := by
    have value := logarithmic K v nz
    rw [order, Int.cast_one] at value
    rw [← map_mul, ← map_one (algebraMap K v.ResidueField), ← value.residue_eq]
    apply congrArg red
    apply Subtype.ext
    change v.uniformizer / t * v.differentialCoeff (dX K) *
      algebraMap K[X] (RatFunc K) p.derivative =
      v.uniformizer * v.differentialCoeff (D K (RatFunc K) (algebraMap K[X] (RatFunc K) p)) / t
    rw [D_algebraMap_polynomial, v.differentialCoeff_smul, div_eq_mul_inv, div_eq_mul_inv]
    ring
  let a := p1PrincipalPartAtom K p c 1 * v.differentialCoeff (dX K)
  have scaled : v.uniformizer * a = ((P c * z : v.toValuationSubring) : RatFunc K) := by
    change v.uniformizer * (algebraMap K[X] (RatFunc K) c / t ^ 1 * v.differentialCoeff (dX K)) =
      algebraMap K[X] (RatFunc K) c * (v.uniformizer / t * v.differentialCoeff (dX K))
    rw [pow_one, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have integral : v.uniformizer * a ∈ v.toValuationSubring :=
    scaled.symm ▸ (P c * z : v.toValuationSubring).property
  have nd : red (P p.derivative) ≠ 0 :=
    right_ne_zero_of_mul_eq_one inverse
  change R.res a = red (P c) / red (P p.derivative)
  rw [R.res_simplePole a integral, show (⟨_, integral⟩ : v.toValuationSubring) = P c * z from
    Subtype.ext scaled, map_mul, eq_div_iff nd, mul_assoc, inverse, mul_one]

theorem finiteTrace {p c : K[X]} (hp : Irreducible p) (hmon : p.Monic)
    (hc : c.degree < p.degree) (R : (finitePlace K hp).LocalResidueData) :
    Algebra.trace K (finitePlace K hp).ResidueField
      (R.res (p1PrincipalPartAtom K p c 1 * (finitePlace K hp).differentialCoeff (dX K))) =
        c.coeff (p.natDegree - 1) := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let B := AdjoinRoot.powerBasis hmon.ne_zero
  have : FiniteDimensional K (AdjoinRoot p) := Module.Finite.of_basis B.basis
  let e : AdjoinRoot p ≃ₐ[K] (finitePlace K hp).ResidueField :=
    residueFieldEquivOfHeightOneSpectrum K (heightOneSpectrumOfIrreducible K hp)
  have small : c.natDegree < B.dim := by
    unfold B
    rw [AdjoinRoot.powerBasis_dim]
    by_cases z : c = 0
    · rw [z, natDegree_zero]
      exact hp.natDegree_pos
    exact natDegree_lt_natDegree z hc
  have formula := B.trace_aeval_div_derivative small
  unfold B at formula
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hmon, AdjoinRoot.powerBasis_gen,
    AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.powerBasis_dim] at formula
  rw [finiteResidue K hp (c := c)]
  change Algebra.trace K (finitePlace K hp).ResidueField
    (e (AdjoinRoot.mk p c) / e (AdjoinRoot.mk p p.derivative)) = _
  rw [← map_div₀]
  exact (Algebra.trace_eq_of_algEquiv e _).trans formula

theorem kaehlerResidueTermKFam_simplePole_pair_sum [DecidableEq (RatFunc K)]
    (Rfam : ∀ v : Place K (RatFunc K), v.CanonicalLocalResidueDataK)
    {p c : K[X]} (hmon : p.Monic) (hp : Irreducible p) (hc : c.degree < p.degree) :
    kaehlerResidueTermKFam Rfam (dX K)
        (diagonalHom K (RatFunc K) (p1PrincipalPartAtom K p c 1)) (finitePlace K hp)
      + kaehlerResidueTermKFam Rfam (dX K)
        (diagonalHom K (RatFunc K) (p1PrincipalPartAtom K p c 1)) (placeInfty K) = 0 := by
  exact (congrArg₂ (fun a b : K => a + b)
    (finiteTrace K hp hmon hc (Rfam _).toLocalResidueData)
    (infinityResidue K hp hmon hc (Rfam _).toLocalResidueData)).trans (add_neg_cancel _)

end AlgebraicCurves.Differentials.Residues.Proofs.RationalSimplePoles.AlgebraicCurve
