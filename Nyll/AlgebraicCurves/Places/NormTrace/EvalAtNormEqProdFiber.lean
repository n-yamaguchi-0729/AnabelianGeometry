/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.RingTheory.NormIdentities
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.NormTrace.ResidueTrace
import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
import StacksFrontier.RingTheory.Norm.BaseChangeProduct

/-!
# Norms of functions regular over a fibre

The residue of the norm is a norm after scalar extension. Stacks gives both the
scalar extension identity and the product formula. The CRT decomposition and
the local multiplicities are those used to compute the residue trace.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.Place IsLocalRing
open scoped AlgebraicCurve.Place.ResidueTrace.Blocks

namespace AlgebraicCurves.Places.Proofs.Place_evalAt_norm_eq_prod_fiber.AlgebraicCurve.Place

export _root_.AlgebraicCurve.Place.ResidueTrace.Blocks
  (conductorIdeal conductorIdeal_ne_bot conductorQuotientAlgebra
    fiberCenterPow conductorIdeal_le_fiberCenterPow fiberCenterPowQuotientAlgebra
    isNilpotent_mk_sub_algebraMap finrank_fiberCenterPow fiberIdeal fiberIdeal_of_mem
    fiberIdeal_of_notMem conductorIdeal_le_fiberIdeal isCoprime_fiberIdeal
    count_normalizedFactors_conductorIdeal conductorIdeal_eq_prod_fiber
    prod_fiberIdeal_le_of_subset conductorIdeal_le_prod_fiberIdeal
    fiberIdealQuotientAlgebra prodFiberIdealQuotientAlgebra finite_quotient_of_conductorLE)

open _root_.AlgebraicCurve.Place.ResidueTrace.Blocks
  (finite_fiberIdeal fiberCRT invariant_congr finrank_fiberCenterPow_eq_mul)

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

variable (v : Place K F)

omit [Algebra K F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] in
theorem conductorIdeal_ne_top : conductorIdeal (F' := F') v ≠ ⊤ := by
  have ker := (RingHom.injective_iff_ker_eq_bot _).mp
    (algebraMap_integralClosureAt_injective (F' := F') v)
  obtain ⟨Q, hQ, over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosureAt F' v) (maximalIdeal v.toValuationSubring) (ker.le.trans bot_le)
  exact ne_top_of_le_ne_top hQ.ne_top (Ideal.map_le_iff_le_comap.mpr over.ge)

omit [Algebra K F'] [IsScalarTower K F F'] in
theorem residue_norm_eq_norm_mk (c : integralClosureAt F' v) :
    IsLocalRing.residue v.toValuationSubring
        (Algebra.norm v.toValuationSubring c)
      = Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
          (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c) := by
  let p := maximalIdeal v.toValuationSubring
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor
    (A := v.toValuationSubring) (integralClosureAt F' v) p
  refine Eq.trans ?_ (Algebra.norm_eq_of_algEquiv e (Ideal.Quotient.mk _ c))
  unfold e
  rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, Stacks.Norm.norm_tmul_one]
  rfl

variable {v} {w : Place K F'}

theorem fiberCenterPow_ne_top (hw : w.restrict F = v) : fiberCenterPow hw ≠ ⊤ := by
  unfold fiberCenterPow
  rw [ne_eq, Ideal.pow_eq_top_iff, ResidueTrace.Blocks.fiberCenterOrder_eq hw,
    ← ramificationIndex_eq_ramificationIdx_fiberCenter v hw]
  exact not_or.mpr ⟨(fiberCenter F' v hw).isPrime.ne_top,
    (w.ramificationIndex_pos (F := F)).ne'⟩

theorem norm_mk_fiberCenterPow (hw : w.restrict F = v) {c : integralClosureAt F' v}
    {r : v.toValuationSubring}
    (hr : c - algebraMap v.toValuationSubring (integralClosureAt F' v) r
      ∈ (fiberCenter F' v hw).asIdeal) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (fiberCenterPow hw) c)
      = IsLocalRing.residue v.toValuationSubring r
          ^ Module.finrank (IsLocalRing.ResidueField v.toValuationSubring)
              (integralClosureAt F' v ⧸ fiberCenterPow hw) :=
  Algebra.norm_eq_pow_finrank_of_isNilpotent_sub_algebraMap
    (isNilpotent_mk_sub_algebraMap hw hr)

variable (v) [HasPrincipalDivisors K F']

local instance : DecidableEq (Place K F') := Classical.decEq _

omit [HasPrincipalDivisors K F'] in
theorem norm_mk_prod_fiberIdeal (c : integralClosureAt F' v) (s : Finset (Place K F')) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (∏ w ∈ s, fiberIdeal v w) c)
      = ∏ w ∈ s,
          Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  classical
  let A (w : s) := integralClosureAt F' v ⧸ fiberIdeal v w.val
  have : ∀ w : s, Module.Finite (IsLocalRing.ResidueField v.toValuationSubring) (A w) :=
    fun w => finite_fiberIdeal v w.val
  have : ∀ w : s, Module.Free (IsLocalRing.ResidueField v.toValuationSubring) (A w) :=
    fun w => Module.Free.of_divisionRing _ _
  obtain ⟨e, reduce⟩ := fiberCRT v s
  rw [← Algebra.norm_eq_of_algEquiv e, reduce, Stacks.Norm.norm_pi_apply
    (R := IsLocalRing.ResidueField v.toValuationSubring) A]
  exact Finset.prod_coe_sort s (fun w =>
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
    (Ideal.Quotient.mk (fiberIdeal v w) c))

theorem norm_mk_conductor_eq_prod_fiber (c : integralClosureAt F' v) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c)
      = ∏ w ∈ v.fiber F',
          Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  refine Eq.trans ?_ (norm_mk_prod_fiberIdeal v c (v.fiber F'))
  exact invariant_congr (fun A [_] [_] x => Algebra.norm _ x) Ideal.le_comap_map
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_prod_fiberIdeal v (v.fiber F')))
    (conductorIdeal_eq_prod_fiber v) c

variable {v}

omit [HasPrincipalDivisors K F'] [FiniteDimensional F F'] in
theorem norm_mk_fiberIdeal_eq_norm_mk_fiberCenterPow {w : Place K F'}
    (hw : w.restrict F = v) (c : integralClosureAt F' v) :
    Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
        (Ideal.Quotient.mk (fiberIdeal v w) c)
      = Algebra.norm (IsLocalRing.ResidueField v.toValuationSubring)
          (Ideal.Quotient.mk (fiberCenterPow hw) c) := by
  exact invariant_congr (fun A [_] [_] x => Algebra.norm _ x)
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberIdeal v w))
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberCenterPow hw))
    (fiberIdeal_of_mem v hw) c

/-- A formula allowing arbitrary residue degrees and zero values. -/
theorem residue_norm_eq_prod_values (c : integralClosureAt F' v) (a : Place K F' → K)
    (ha : ∀ w ∈ v.fiber F', w.HasValue (algebraMap (integralClosureAt F' v) F' c) (a w)) :
    residue v.toValuationSubring (Algebra.norm v.toValuationSubring c) =
      ∏ w ∈ v.fiber F',
        algebraMap K v.ResidueField (a w) ^ (w.ramificationIndex F * w.inertiaDeg F) := by
  refine (residue_norm_eq_norm_mk v c).trans ((norm_mk_conductor_eq_prod_fiber v c).trans ?_)
  refine Finset.prod_congr rfl fun w hw => ?_
  have over := Place.mem_fiber.mp hw
  have branch := ResidueTrace.Assembly.sub_constant_mem_fiberCenter over c (ha w hw)
  refine (norm_mk_fiberIdeal_eq_norm_mk_fiberCenterPow over c).trans
    ((norm_mk_fiberCenterPow over branch).trans ?_)
  rw [finrank_fiberCenterPow_eq_mul over, v.residue_algebraMap]

theorem residue_norm_eq_prod_evalAt (_hv : v.IsRational)
    (hrat : ∀ w ∈ v.fiber F', Place.IsRational w) {c : integralClosureAt F' v}
    (hc : algebraMap (integralClosureAt F' v) F' c ≠ 0)
    (hord : ∀ w ∈ v.fiber F', w.ord (algebraMap (integralClosureAt F' v) F' c) = 0) :
    IsLocalRing.residue v.toValuationSubring (Algebra.norm v.toValuationSubring c)
      = ∏ w ∈ v.fiber F',
          algebraMap K v.ResidueField
              (w.evalAt (algebraMap (integralClosureAt F' v) F' c))
            ^ w.ramificationIndex F := by
  refine (residue_norm_eq_prod_values c
    (fun w => w.evalAt (algebraMap (integralClosureAt F' v) F' c))
    (fun w hw => w.hasValue_evalAt_of_ord_nonneg (hrat w hw) _ hc (hord w hw).ge)).trans ?_
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [((w.isRational_iff_restrict_and_inertiaDeg_one (F := F)).mp (hrat w hw)).2, mul_one]

/-- Descend all the specified residues to a value of the field norm. -/
theorem _root_.AlgebraicCurve.Place.hasValue_norm_of_fiber
    (v : Place K F) (f : F') (a : Place K F' → K)
    (ha : ∀ w ∈ v.fiber F', w.HasValue f (a w)) :
    v.HasValue (Algebra.norm F f)
      (∏ w ∈ v.fiber F', a w ^ (w.ramificationIndex F * w.inertiaDeg F)) := by
  obtain ⟨c, rfl⟩ := v.exists_integralClosureAt_of_forall_mem fun w hw =>
    (ha w (Place.mem_fiber.mpr hw)).mem
  rw [← Algebra.algebraMap_intNorm (A := v.toValuationSubring) (K := F) (L := F')
    (B := integralClosureAt F' v), Algebra.intNorm_eq_norm]
  refine (v.hasValue_iff _ _).mpr ⟨(Algebra.norm v.toValuationSubring c).property, ?_⟩
  refine (residue_norm_eq_prod_values c a ha).trans ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ => (map_pow _ _ _).symm

end AlgebraicCurves.Places.Proofs.Place_evalAt_norm_eq_prod_fiber.AlgebraicCurve.Place

theorem _root_.AlgebraicCurve.Place.evalAt_norm_eq_prod_fiber {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional
  F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F'] (v : Place K F) (f : F') (hf : f ≠
  0) (hv : v.IsRational) (hrat : ∀ w ∈ v.fiber F', Place.IsRational w) (hord : ∀ w ∈ v.fiber F',
  w.ord f = 0) : v.evalAt (Algebra.norm F f) = ∏ w ∈ v.fiber F', w.evalAt f ^ (w.ramificationIndex
  F) := by
  have value := v.hasValue_norm_of_fiber f (fun w => w.evalAt f)
    (fun w hw => w.hasValue_evalAt_of_ord_nonneg (hrat w hw) f hf (hord w hw).ge)
  apply v.algebraMap_residueField_injective
  refine ((v.algebraMap_evalAt hv value.mem).trans value.residue_eq).trans ?_
  apply congrArg (algebraMap K v.ResidueField)
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [((w.isRational_iff_restrict_and_inertiaDeg_one (F := F)).mp (hrat w hw)).2, mul_one]

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
