/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Algebra.Polynomial.Lifts
public import Nyll.SchemeTheory.FunctionFields.Valuations.PurelyInseparable
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime

import StacksFrontier.RingTheory.IntegralClosure.DedekindDomain
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.DedekindDomain.Dvr
import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.IntegralCriterion
import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.FinsumRamificationIdxMulInertiaDegEqFinrank

/-!
# Places and primes of the normalization

The centre of a place is the kernel of reduction on a chart. Over a DVR the
general valuation-ring correspondence identifies these centres with all the
height-one primes in the normalization. Finiteness follows from the fundamental
identity and injectivity through a purely inseparable extension.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve

namespace Place

section IntegrallyClosed

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F)

theorem ord_neg (f : F) : w.ord (-f) = w.ord f := by
  unfold ord
  rw [Valuation.map_neg]

theorem mem_of_eval_monic_eq_zero {P : Polynomial F} (hP : P.Monic)
    (hcoeff : ∀ i, P.coeff i ∈ w.toValuationSubring) {x : F} (hx : P.eval x = 0) :
    x ∈ w.toValuationSubring := by
  have deg : P.natDegree ≠ 0 := by
    intro hd
    have eq := eq_C_of_natDegree_eq_zero hd
    rw [eq, eval_C] at hx
    exact hP.ne_zero (eq.trans ((congrArg C hx).trans C_0))
  have coeff (i : ℕ) : IsIntegral w.toValuationSubring (P.coeff i) :=
    show IsIntegral w.toValuationSubring
      (algebraMap w.toValuationSubring F ⟨_, hcoeff i⟩) from isIntegral_algebraMap
  exact LocalSubring.mem_of_isMax_of_isIntegral w.toValuationSubring.isMax_toLocalSubring
    (IsIntegral.of_aeval_monic_of_isIntegral_coeff hP deg
      (show IsIntegral w.toValuationSubring (P.eval x) by rw [hx]; exact isIntegral_zero) coeff)

theorem mem_maximalIdeal_iff_ord_pos {x : F} (hx : x ≠ 0)
    (hmem : x ∈ w.toValuationSubring) :
    (⟨x, hmem⟩ : w.toValuationSubring) ∈ IsLocalRing.maximalIdeal w.toValuationSubring ↔
      0 < w.ord x := by
  exact (w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos hmem).trans (or_iff_right hx)

end IntegrallyClosed

section Chart

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
variable (w : Place K F)

/-- Restrict the chart coefficient map to the valuation subring. -/
def chartHom (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    R →+* w.toValuationSubring :=
  (algebraMap R F).codRestrict w.toValuationSubring.toSubring hw

variable (R) in
/-- The centre ideal obtained by pulling back the maximal ideal of the place. -/
def center (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) : Ideal R :=
  (IsLocalRing.maximalIdeal w.toValuationSubring).comap (chartHom w hw)

instance (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    (center R w hw).IsPrime :=
  Ideal.comap_isPrime _ _

omit [IsDedekindDomain R] [IsFractionRing R F] in
theorem mem_center_iff (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) {r : R} :
    r ∈ center R w hw ↔
      (⟨algebraMap R F r, hw r⟩ : w.toValuationSubring) ∈
        IsLocalRing.maximalIdeal w.toValuationSubring :=
  Iff.rfl

omit [IsDedekindDomain R] in
theorem mem_center_iff_ord_pos (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring)
    {r : R} (hr : r ≠ 0) :
    r ∈ center R w hw ↔ 0 < w.ord (algebraMap R F r) := by
  exact w.mem_maximalIdeal_iff_ord_pos
    (fun eq => hr (IsFractionRing.injective R F (eq.trans (map_zero _).symm))) (hw r)

omit [IsDedekindDomain R] [IsFractionRing R F] in
private theorem center_ker_residue
    (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    center R w hw = RingHom.ker ((residue w.toValuationSubring).comp (chartHom w hw)) :=
  Ideal.ext fun r => (residue_eq_zero_iff (chartHom w hw r)).symm

theorem center_ne_bot (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    center R w hw ≠ ⊥ := by
  intro zero
  rw [center_ker_residue] at zero
  apply w.ne_top'
  apply top_unique
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have unit : IsUnit (chartHom w hw b) :=
    (residue_ne_zero_iff_isUnit _).mp fun h =>
      nonZeroDivisors.ne_zero hb (Ideal.mem_bot.mp
        (zero ▸ (show b ∈ RingHom.ker ((residue w.toValuationSubring).comp (chartHom w hw))
          from h)))
  rw [div_eq_mul_inv]
  exact mul_mem (hw a) (Submonoid.inv_mem_of_isUnit (S := w.toValuationSubring) unit)

variable (R) in
/-- The centre regarded as a height-one prime of the base ring. -/
def centerHeightOneSpectrum (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    HeightOneSpectrum R :=
  ⟨center R w hw, inferInstance, center_ne_bot w hw⟩
@[simp]
theorem centerHeightOneSpectrum_asIdeal
    (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    (centerHeightOneSpectrum R w hw).asIdeal = center R w hw := rfl

theorem toValuationSubring_eq_of_forall_mem
    (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    w.toValuationSubring =
      HeightOneSpectrum.valuationSubringAtPrime F (centerHeightOneSpectrum R w hw) := by
  obtain ⟨q, eq, detect⟩ :=
    w.toValuationSubring.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem hw w.ne_top'
  have same : q = centerHeightOneSpectrum R w hw := HeightOneSpectrum.ext
    (Ideal.ext fun a => (detect a).trans
      (w.toValuationSubring.coe_mem_nonunits_iff (a := chartHom w hw a)))
  exact same ▸ eq

theorem valuationSubringAtPrime_centerHeightOneSpectrum_le
    (hw : ∀ r : R, algebraMap R F r ∈ w.toValuationSubring) :
    HeightOneSpectrum.valuationSubringAtPrime F (centerHeightOneSpectrum R w hw) ≤
      w.toValuationSubring :=
  (toValuationSubring_eq_of_forall_mem w hw).ge

theorem finite_setOf_forall_mem_and_ord_pos {r₀ : R} (hr₀ : r₀ ≠ 0) :
    {w : Place K F | (∀ r : R, algebraMap R F r ∈ w.toValuationSubring) ∧
      0 < w.ord (algebraMap R F r₀)}.Finite := by
  have primes : {p : HeightOneSpectrum R | p.asIdeal ∣ Ideal.span {r₀}}.Finite :=
    Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.mp hr₀)
  have rings := primes.image (HeightOneSpectrum.valuationSubringAtPrime F)
  refine (rings.preimage (Place.toValuationSubring_injective (K := K)).injOn).subset ?_
  rintro u ⟨regular, pos⟩
  exact ⟨centerHeightOneSpectrum R u regular, Ideal.dvd_span_singleton.mpr
    ((u.mem_center_iff_ord_pos regular hr₀).mpr pos),
    (u.toValuationSubring_eq_of_forall_mem regular).symm⟩

end Chart

section SeparableExtension

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

variable (F') in
/-- The valuation-subring algebra structure induced by the original field extension map. -/
@[reducible] def valuationSubringAlgebra (v : Place K F) : Algebra v.toValuationSubring F' :=
  ((algebraMap F F').comp (algebraMap v.toValuationSubring F)).toAlgebra

section Setup

variable (v : Place K F)

variable (F') in
/-- The integral closure of the base place valuation subring in the extension field. -/
abbrev integralClosureAt : Type _ := integralClosure v.toValuationSubring F'

instance : IsFractionRing (integralClosureAt F' v) F' :=
  integralClosure.isFractionRing_of_finite_extension (A := v.toValuationSubring) F F'

instance : Module.Finite v.toValuationSubring (integralClosureAt F' v) :=
  IsIntegralClosure.finite v.toValuationSubring F F' _

instance : IsDedekindDomain (integralClosureAt F' v) :=
  (IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite
    v.toValuationSubring F F' (integralClosureAt F' v)).1

omit [Algebra K F'] [IsScalarTower K F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'] in
theorem algebraMap_integralClosureAt_injective :
    Function.Injective
      (algebraMap v.toValuationSubring (integralClosureAt F' v)) :=
  ValuationSubring.DVR.algebraMap_integralClosure_injective F

omit [Algebra K F'] [IsScalarTower K F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'] in
/-- The integral closure of a place valuation ring in a field extension is not a field. -/
theorem not_isField_integralClosureAt : ¬ IsField (integralClosureAt F' v) := by
  exact mt (Algebra.IsIntegral.isField_iff_isField (R := v.toValuationSubring)
    (S := integralClosureAt F' v) (algebraMap_integralClosureAt_injective v)).mpr
    (ValuationSubring.not_isField_of_ne_top F v.ne_top')

instance : Module.IsTorsionFree v.toValuationSubring (integralClosureAt F' v) :=
  ValuationSubring.DVR.isTorsionFree_integralClosure F

theorem maximalIdeal_ne_bot :
    IsLocalRing.maximalIdeal v.toValuationSubring ≠ ⊥ := by
  exact IsDiscreteValuationRing.not_a_field v.toValuationSubring

end Setup

section Center

variable {v : Place K F} {w : Place K F'}

omit [FiniteDimensional F F'] in
theorem extendsBase (hw : w.restrict F = v) :
    ValuationSubring.DVR.Over v.toValuationSubring w.toValuationSubring :=
  (ValuationSubring.DVR.over_iff_comap_eq v.toValuationSubring w.toValuationSubring).mpr
    (congrArg Place.toValuationSubring hw)

omit [FiniteDimensional F F'] in
theorem forall_mem_of_restrict_eq (hw : w.restrict F = v) (c : integralClosureAt F' v) :
    algebraMap (integralClosureAt F' v) F' c ∈ w.toValuationSubring := by
  exact (ValuationSubring.DVR.integralClosureHom w.toValuationSubring
    (extendsBase hw).mem c).property

variable (F' v) in
/-- The height-one centre of an extending place in the integral closure. -/
def fiberCenter (hw : w.restrict F = v) : HeightOneSpectrum (integralClosureAt F' v) :=
  ValuationSubring.DVR.primeAtCenter F w.toValuationSubring (extendsBase hw)

theorem mem_fiberCenter_iff_ord_pos (hw : w.restrict F = v) {c : integralClosureAt F' v}
    (hc : c ≠ 0) :
    c ∈ (fiberCenter F' v hw).asIdeal ↔
      0 < w.ord (algebraMap (integralClosureAt F' v) F' c) :=
  mem_center_iff_ord_pos w (forall_mem_of_restrict_eq hw) hc

theorem toValuationSubring_eq_of_restrict_eq (hw : w.restrict F = v) :
    w.toValuationSubring =
      HeightOneSpectrum.valuationSubringAtPrime F' (fiberCenter F' v hw) :=
  (ValuationSubring.DVR.valuationSubringAtCenter_eq F w.toValuationSubring (extendsBase hw)).symm

theorem mem_maximalIdeal_iff_ord_pos' {r : v.toValuationSubring} (hr : r ≠ 0) :
    r ∈ IsLocalRing.maximalIdeal v.toValuationSubring ↔
      0 < v.ord (algebraMap v.toValuationSubring F r) := by
  exact v.mem_maximalIdeal_iff_ord_pos (show (r : F) ≠ 0 from fun h => hr (Subtype.ext h))
    r.property

omit [Algebra K F'] [IsScalarTower K F F'] [FiniteDimensional F F']
  [Algebra.IsSeparable F F'] in
theorem algebraMap_integralClosureAt_ne_zero {r : v.toValuationSubring} (hr : r ≠ 0) :
    algebraMap v.toValuationSubring (integralClosureAt F' v) r ≠ 0 := fun h =>
  hr (algebraMap_integralClosureAt_injective v (by rw [h, map_zero]))

omit [FiniteDimensional F F'] in
theorem ord_algebraMap_integralClosureAt (hw : w.restrict F = v) (r : v.toValuationSubring) :
    w.ord (algebraMap (integralClosureAt F' v) F'
        (algebraMap v.toValuationSubring (integralClosureAt F' v) r))
      = w.ramificationIndex F * v.ord (algebraMap v.toValuationSubring F r) := by
  rw [← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply v.toValuationSubring F F', w.ord_restrict, hw]

omit [FiniteDimensional F F'] in
theorem fiberCenter_liesOver (hw : w.restrict F = v) :
    (fiberCenter F' v hw).asIdeal.LiesOver
      (IsLocalRing.maximalIdeal v.toValuationSubring) := by
  exact ValuationSubring.DVR.liesOver_maximalIdeal (fiberCenter F' v hw)

end Center

section Bijection

variable {v : Place K F}

/-- The extending place given by a height-one prime of the integral closure. -/
def placeOfPrime (P : HeightOneSpectrum (integralClosureAt F' v)) : Place K F' where
  toValuationSubring := HeightOneSpectrum.valuationSubringAtPrime F' P
  algebraMap_mem' a := by
    rw [IsScalarTower.algebraMap_apply K F F']
    exact (ValuationSubring.DVR.over_valuationSubringAtPrime P).mem
      (algebraMap K v.toValuationSubring a)
  ne_top' := ValuationSubring.DVR.ne_top_of_over F _
    (ValuationSubring.DVR.over_valuationSubringAtPrime P)
  isPrincipalIdealRing' :=
    (IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      (integralClosureAt F' v) P.ne_bot (P.valuationSubringAtPrime F')).toIsPrincipalIdealRing

omit [Algebra.IsSeparable F F'] in
@[simp]
theorem placeOfPrime_toValuationSubring (P : HeightOneSpectrum (integralClosureAt F' v)) :
    (placeOfPrime P).toValuationSubring = HeightOneSpectrum.valuationSubringAtPrime F' P :=
  rfl

section PrimeValuation

omit [Algebra.IsSeparable F F']

variable (v)

/-- The place valuation ring receives the actual finite normalization algebra map. -/
@[reducible]
noncomputable def placeOfPrimeAlgebra (P : HeightOneSpectrum (integralClosureAt F' v)) :
    Algebra (integralClosureAt F' v) (placeOfPrime P).toValuationSubring := by
  change Algebra (integralClosureAt F' v) (HeightOneSpectrum.valuationSubringAtPrime F' P)
  infer_instance

attribute [local instance] placeOfPrimeAlgebra

/-- This normalization algebra map factors the original inclusion into the extension field. -/
theorem placeOfPrimeIsScalarTower (P : HeightOneSpectrum (integralClosureAt F' v)) :
    IsScalarTower (integralClosureAt F' v) (placeOfPrime P).toValuationSubring F' := by
  change IsScalarTower (integralClosureAt F' v) (HeightOneSpectrum.valuationSubringAtPrime F' P) F'
  infer_instance

/-- The actual place valuation ring is the localization at the chosen normalization prime. -/
theorem placeOfPrimeIsLocalization (P : HeightOneSpectrum (integralClosureAt F' v)) :
    IsLocalization.AtPrime (placeOfPrime P).toValuationSubring P.asIdeal := by
  change IsLocalization.AtPrime (HeightOneSpectrum.valuationSubringAtPrime F' P) P.asIdeal
  infer_instance

end PrimeValuation

theorem restrict_placeOfPrime (P : HeightOneSpectrum (integralClosureAt F' v)) :
    (placeOfPrime P).restrict F = v := by
  exact Place.ext ((ValuationSubring.DVR.over_iff_comap_eq v.toValuationSubring
    (P.valuationSubringAtPrime F')).mp
    (ValuationSubring.DVR.over_valuationSubringAtPrime P))

/-- An element integral in every place above `v` lies in the integral closure at `v`. -/
theorem exists_integralClosureAt_of_forall_mem (v : Place K F) {f : F'}
    (hf : ∀ w : Place K F', w.restrict F = v → f ∈ w.toValuationSubring) :
    ∃ c : integralClosureAt F' v, algebraMap (integralClosureAt F' v) F' c = f := by
  let R := integralClosure v.toValuationSubring F'
  apply IsIntegrallyClosed.isIntegral_iff.mp
  change IsIntegral R.toSubring f
  apply R.toSubring.isIntegral_of_mem_all_valuationSubrings
  intro O contains
  rcases eq_or_ne O ⊤ with rfl | proper
  · exact ValuationSubring.mem_top _
  obtain ⟨P, eq, _⟩ := O.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
    (R := integralClosureAt F' v) (fun a => contains a.property) proper
  rw [eq]
  exact hf (placeOfPrime P) (restrict_placeOfPrime P)

theorem fiberCenter_placeOfPrime (P : HeightOneSpectrum (integralClosureAt F' v)) :
    fiberCenter F' v (restrict_placeOfPrime P) = P := by
  exact ValuationSubring.DVR.primeAtCenter_valuationSubringAtPrime F P

theorem eq_of_fiberCenter_eq {w w' : Place K F'} (hw : w.restrict F = v)
    (hw' : w'.restrict F = v)
    (h : fiberCenter F' v hw = fiberCenter F' v hw') : w = w' := by
  apply Place.ext
  exact (ValuationSubring.DVR.eq_iff_center_eq F _ _ (extendsBase hw) (extendsBase hw')).mpr
    (congrArg HeightOneSpectrum.asIdeal h)

end Bijection

section Fiber

variable (v : Place K F)

variable (F') in
/-- The correspondence between places restricting to the base place and integral-closure primes. -/
def fiberEquiv :
    {w : Place K F' // w.restrict F = v} ≃ HeightOneSpectrum (integralClosureAt F' v) where
  toFun w := fiberCenter F' v w.property
  invFun P := ⟨placeOfPrime P, restrict_placeOfPrime P⟩
  left_inv w := Subtype.ext (eq_of_fiberCenter_eq (restrict_placeOfPrime _) w.property
    (fiberCenter_placeOfPrime (fiberCenter F' v w.property)))
  right_inv P := fiberCenter_placeOfPrime P
@[simp]
theorem fiberEquiv_apply (w : {w : Place K F' // w.restrict F = v}) :
    fiberEquiv F' v w = fiberCenter F' v w.property := rfl
@[simp]
theorem fiberEquiv_symm_apply (P : HeightOneSpectrum (integralClosureAt F' v)) :
    ((fiberEquiv F' v).symm P : Place K F') = placeOfPrime P := rfl

private theorem finite_setOf_restrict_eq_of_isSeparable :
    {w : Place K F' | w.restrict F = v}.Finite := by
  have finite := (ValuationSubring.finsum_ramificationIdx_mul_inertiaDeg_eq_finrank
    (F := F') v.toValuationSubring).1
  refine (finite.preimage (Place.toValuationSubring_injective (K := K)).injOn).subset ?_
  intro w hw x
  exact SetLike.ext_iff.mp (congrArg Place.toValuationSubring
    (show w.restrict F = v from hw)) x

end Fiber
end SeparableExtension

section Fiber

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] (v : Place K F)

/-- Finiteness of a place fiber for an arbitrary finite extension.  Restriction
through the maximal separable subextension is injective because its remaining
extension is purely inseparable. -/
theorem finite_setOf_restrict_eq : {w : Place K F' | w.restrict F = v}.Finite := by
  let E := separableClosure F F'
  have : IsScalarTower K E F' := IsScalarTower.to₁₃₄ K F E F'
  let r : Place K F' → Place K E := fun w => w.restrict E
  have inj : Function.Injective r := by
    intro w u eq
    apply Place.ext
    exact FieldArithmetic.Chapter06.PurelyInseparableValuation.restriction_injective
      (F := E) (E := F') (congrArg Place.toValuationSubring eq)
  refine ((finite_setOf_restrict_eq_of_isSeparable (F' := E) v).preimage inj.injOn).subset ?_
  intro w hw
  change (w.restrict E).restrict F = v
  refine Eq.trans ?_ (show w.restrict F = v from hw)
  apply Place.ext
  rw [restrict_toValuationSubring, restrict_toValuationSubring,
    restrict_toValuationSubring, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq F E F']

variable (F') in
/-- The finite set of extending places whose restriction is the given base place. -/
def fiberOver : Finset (Place K F') :=
  (finite_setOf_restrict_eq (F' := F') v).toFinset
@[simp]
theorem mem_fiberOver {w : Place K F'} : w ∈ v.fiberOver F' ↔ w.restrict F = v := by
  rw [fiberOver, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem restrict_mem_fiberOver (w : Place K F') : w ∈ (w.restrict F).fiberOver F' :=
  (mem_fiberOver _).mpr rfl

theorem restrict_eq_of_mem_fiberOver {w : Place K F'} (hw : w ∈ v.fiberOver F') :
    w.restrict F = v :=
  (mem_fiberOver v).mp hw

theorem subset_fiberOver_of_forall_restrict_eq {S : Finset (Place K F')}
    (hS : ∀ w ∈ S, w.restrict F = v) : S ⊆ v.fiberOver F' :=
  fun w hw => (mem_fiberOver v).mpr (hS w hw)

/-- Extending places correspond to the primes in the normalization over the base maximal ideal. -/
def fiberOverEquivPrimesOver
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (v : Place K F) :
    (v.fiberOver F' : Type _) ≃
      (IsLocalRing.maximalIdeal v.toValuationSubring).primesOver (integralClosureAt F' v) := by
  let A := v.toValuationSubring
  let B := integralClosureAt F' v
  let p := IsLocalRing.maximalIdeal A
  let toPrimes : HeightOneSpectrum B ≃ p.primesOver B :=
    { toFun Q := ⟨Q.asIdeal, Q.isPrime, ValuationSubring.DVR.liesOver_maximalIdeal Q⟩
      invFun Q := ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver (maximalIdeal_ne_bot v)
        Q.property⟩
      left_inv Q := HeightOneSpectrum.ext rfl
      right_inv Q := Subtype.ext rfl }
  exact
    (Equiv.subtypeEquivRight (fun _ => mem_fiberOver v)).trans ((v.fiberEquiv F').trans toPrimes)

theorem card_fiberOver_eq [Algebra.IsSeparable F F'] :
    (v.fiberOver F').card =
      (IsDedekindDomain.primesOverFinset (IsLocalRing.maximalIdeal v.toValuationSubring)
        (integralClosureAt F' v)).card := by
  classical
  have bij := Nat.card_congr (fiberOverEquivPrimesOver (F' := F') v)
  rw [Nat.card_eq_finsetCard, Nat.card_coe_set_eq] at bij
  rw [bij, ← coe_primesOverFinset (maximalIdeal_ne_bot v), Set.ncard_coe_finset]

theorem fiber_eq_fiberOver [HasPrincipalDivisors K F'] : v.fiber F' = v.fiberOver F' :=
  Finset.ext fun w => by rw [mem_fiber, mem_fiberOver]

end Fiber

end Place

end AlgebraicCurve

end
