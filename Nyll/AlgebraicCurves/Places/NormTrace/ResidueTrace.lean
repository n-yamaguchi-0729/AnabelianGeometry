/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.Ramification.LeOrdIffMemPowFiberCenter
public import Nyll.AlgebraicCurves.Places.Orders.EqOrdAddHom
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Nyll.SchemeTheory.FiniteEtale.Henselian.PointedEtale
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Trace.Quotient
import StacksFrontier.LinearAlgebra.BlockTrace
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-!
# Residue algebras of a finite fibre

Index the ideal factorization by places using the bijection with primes over the
base point. The same Chinese remainder map computes both trace and norm. A
specified residue in the constant field determines the scalar in each local
factor even when the place itself is not rational.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain WithZero IsLocalRing UniqueFactorizationMonoid
open AlgebraicCurve

namespace AlgebraicCurve.Place.ResidueTrace

section AbstractTrace

theorem trace_of_subsingleton {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Subsingleton A] (a : A) : Algebra.trace R A a = 0 := by
  exact (congrArg (Algebra.trace R A) (Subsingleton.elim a 0)).trans (map_zero _)

theorem trace_eq_smul_finrank_of_isNilpotent_sub_algebraMap {R A : Type*}
    [CommRing R] [IsReduced R] [StrongRankCondition R] [CommRing A] [Algebra R A]
    [Module.Free R A] {a : A} {μ : R} (h : IsNilpotent (a - algebraMap R A μ)) :
    Algebra.trace R A a = Module.finrank R A • μ := by
  have nil := (Algebra.isNilpotent_trace_of_isNilpotent (R := R) h).eq_zero
  rw [map_sub, Algebra.trace_algebraMap] at nil
  exact sub_eq_zero.mp nil

/-- Localization preserves every thickening. In the local DVR its length
is the exponent, so restriction of scalars gives the same residue weight
for every layer, measured by the case of exponent one. -/
private theorem lengthAtPower (A : Type*) [CommRing A] [IsLocalRing A]
    {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra A B]
    (P : Ideal B) [P.IsMaximal] [P.LiesOver (maximalIdeal A)] (hp : P ≠ ⊥) (n : ℕ) :
    Module.length A (B ⧸ P ^ n) = n * Module.length A (B ⧸ P) := by
  let D := Localization.AtPrime P
  have : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
  have : IsLocalHom (algebraMap A D) :=
    EtaleFundamentalGroups.isLocalHom_algebraMap_localizationAtPrime_of_liesOver_maximalIdeal P
  have calcLength (m : ℕ) : Module.length A (B ⧸ P ^ m) =
      m * Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField D) := by
    let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow P D m).restrictScalars A
    rw [e.toLinearEquiv.length_eq, IsLocalRing.length_restrictScalars A D,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  have first := calcLength 1
  rw [pow_one, Nat.cast_one, one_mul] at first
  exact (calcLength n).trans (congrArg (fun z => (n : ℕ∞) * z) first.symm)

end AbstractTrace

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

namespace Blocks

open _root_.AlgebraicCurve.Place

local instance : DecidableEq (Place K F') := Classical.decEq _

variable (v : Place K F)

scoped instance instFreeIntegralClosureAt : Module.Free v.toValuationSubring (integralClosureAt F'
  v) :=
  Module.free_of_finite_type_torsion_free'

/-- Extension of the maximal ideal to the integral closure. -/
abbrev conductorIdeal : Ideal (integralClosureAt F' v) :=
  (IsLocalRing.maximalIdeal v.toValuationSubring).map
    (algebraMap v.toValuationSubring (integralClosureAt F' v))

omit [Algebra K F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F'] in
theorem conductorIdeal_ne_bot : conductorIdeal (F' := F') v ≠ ⊥ := by
  exact (Ideal.map_eq_bot_iff_of_injective
    (algebraMap_integralClosureAt_injective (F' := F') v)).not.mpr (maximalIdeal_ne_bot v)

noncomputable scoped instance conductorQuotientAlgebra :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ conductorIdeal (F' := F') v) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

omit [Algebra K F'] [IsScalarTower K F F'] in
theorem residue_trace_eq_trace_mk (c : integralClosureAt F' v) :
    IsLocalRing.residue v.toValuationSubring
        (Algebra.trace v.toValuationSubring (integralClosureAt F' v) c)
      = Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ conductorIdeal (F' := F') v)
          (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c) :=
  (Algebra.trace_quotient_mk (R := v.toValuationSubring) (S := integralClosureAt F' v) c).symm

omit [Algebra K F'] [IsScalarTower K F F'] in
theorem finite_quotient_of_conductorLE (Q : Ideal (integralClosureAt F' v))
    [Algebra (IsLocalRing.ResidueField v.toValuationSubring) (integralClosureAt F' v ⧸ Q)]
    [IsScalarTower v.toValuationSubring (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ Q)] :
    Module.Finite (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ Q) :=
  Module.Finite.of_restrictScalars_finite v.toValuationSubring
    (IsLocalRing.ResidueField v.toValuationSubring) (integralClosureAt F' v ⧸ Q)

variable {v} {w : Place K F'}

/-- Order of the conductor at a fiber center, also defined before imposing finiteness. -/
abbrev fiberCenterOrder (hw : w.restrict F = v) : ℕ :=
  sSup {n : ℕ | conductorIdeal (F' := F') v ≤ (fiberCenter F' v hw).asIdeal ^ n}

/-- The prime power with exponent given by the ramification index. -/
abbrev fiberCenterPow (hw : w.restrict F = v) : Ideal (integralClosureAt F' v) :=
  (fiberCenter F' v hw).asIdeal ^ fiberCenterOrder hw

omit [FiniteDimensional F F'] in
theorem conductorIdeal_le_fiberCenterPow (hw : w.restrict F = v) :
    conductorIdeal (F' := F') v ≤ fiberCenterPow hw := by
  let S := {n : ℕ | conductorIdeal (F' := F') v ≤ (fiberCenter F' v hw).asIdeal ^ n}
  have hz : 0 ∈ S := by
    change conductorIdeal (F' := F') v ≤ (fiberCenter F' v hw).asIdeal ^ (0 : ℕ)
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  change sSup S ∈ S
  by_cases h : BddAbove S
  · exact Nat.sSup_mem ⟨0, hz⟩ h
  · rwa [Nat.sSup_of_not_bddAbove h]

theorem fiberCenterOrder_eq (hw : w.restrict F = v) :
    fiberCenterOrder hw = (fiberCenter F' v hw).asIdeal.ramificationIdx v.toValuationSubring := by
  let Q := fiberCenter F' v hw
  let p := maximalIdeal v.toValuationSubring
  have : Q.asIdeal.IsPrime := Q.isPrime
  have : Q.asIdeal.LiesOver p := fiberCenter_liesOver hw
  have h := conductorIdeal_ne_bot (F' := F') v
  have hf := (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime).finiteMultiplicity_iff_ne_zero.mpr h
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p Q.asIdeal h]
  exact IsGreatest.csSup_eq ⟨Ideal.le_of_dvd (pow_multiplicity_dvd _ _),
    fun _ hn => hf.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.mpr hn)⟩

noncomputable scoped instance fiberCenterPowQuotientAlgebra (hw : w.restrict F = v) :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPow hw) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberCenterPow hw))

scoped instance instFiniteFiberCenterPowQuot (hw : w.restrict F = v) :
    Module.Finite (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPow hw) := by
  have : IsScalarTower v.toValuationSubring
      (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPow hw) := IsScalarTower.of_algebraMap_eq' rfl
  exact finite_quotient_of_conductorLE v (fiberCenterPow hw)

scoped instance instFreeFiberCenterPowQuot (hw : w.restrict F = v) :
    Module.Free (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPow hw) :=
  Module.Free.of_divisionRing _ _

omit [FiniteDimensional F F'] in
theorem isNilpotent_mk_sub_algebraMap (hw : w.restrict F = v) {c : integralClosureAt F' v}
    {r : v.toValuationSubring}
    (hr : c - algebraMap v.toValuationSubring (integralClosureAt F' v) r
      ∈ (fiberCenter F' v hw).asIdeal) :
    IsNilpotent (Ideal.Quotient.mk (fiberCenterPow hw) c
      - algebraMap (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberCenterPow hw)
          (IsLocalRing.residue v.toValuationSubring r)) := by
  let P := (fiberCenter F' v hw).asIdeal
  let e := fiberCenterOrder hw
  change IsNilpotent (Ideal.Quotient.mk (P ^ e) c - Ideal.Quotient.mk (P ^ e)
    (algebraMap v.toValuationSubring (integralClosureAt F' v) r))
  refine ⟨e, ?_⟩
  rw [← map_sub, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr e)

omit [FiniteDimensional F F'] in
theorem trace_mk_fiberCenterPow (hw : w.restrict F = v) {c : integralClosureAt F' v}
    {r : v.toValuationSubring}
    (hr : c - algebraMap v.toValuationSubring (integralClosureAt F' v) r
      ∈ (fiberCenter F' v hw).asIdeal) :
    Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ fiberCenterPow hw)
        (Ideal.Quotient.mk (fiberCenterPow hw) c)
      = Module.finrank (IsLocalRing.ResidueField v.toValuationSubring)
            (integralClosureAt F' v ⧸ fiberCenterPow hw)
          • IsLocalRing.residue v.toValuationSubring r :=
  trace_eq_smul_finrank_of_isNilpotent_sub_algebraMap (isNilpotent_mk_sub_algebraMap hw hr)

/-- Dimension of a local factor, including the residue field degree. -/
theorem finrank_fiberCenterPow_eq_mul (hw : w.restrict F = v) :
    Module.finrank (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberCenterPow hw) =
      w.ramificationIndex F * w.inertiaDeg F := by
  let Q := fiberCenter F' v hw
  let p := IsLocalRing.maximalIdeal v.toValuationSubring
  have : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal Q.ne_bot
  have : Q.asIdeal.LiesOver p := fiberCenter_liesOver hw
  let A := v.toValuationSubring
  let B := integralClosureAt F' v
  have : IsScalarTower A (IsLocalRing.ResidueField A) (B ⧸ fiberCenterPow hw) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (IsLocalRing.ResidueField A) (B ⧸ Q.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.LiesOver.over (p := p) (P := Q.asIdeal)).le
  have : IsScalarTower A (IsLocalRing.ResidueField A) (B ⧸ Q.asIdeal) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite (IsLocalRing.ResidueField A) (B ⧸ Q.asIdeal) :=
    finite_quotient_of_conductorLE v Q.asIdeal
  have dim := lengthAtPower A Q.asIdeal Q.ne_bot (fiberCenterOrder hw)
  change Module.length A (B ⧸ fiberCenterPow hw) =
    (fiberCenterOrder hw : ℕ∞) * Module.length A (B ⧸ Q.asIdeal) at dim
  rw [Module.length_eq_of_surjective (M := B ⧸ fiberCenterPow hw)
      (IsLocalRing.residue_surjective (R := A)),
    Module.length_eq_of_surjective (M := B ⧸ Q.asIdeal)
      (IsLocalRing.residue_surjective (R := A)),
    Module.length_eq_finrank, Module.length_eq_finrank, ← Nat.cast_mul] at dim
  rw [_root_.AlgebraicCurve.Place.ramificationIndex_eq_ramificationIdx_fiberCenter v hw,
    _root_.AlgebraicCurve.Place.inertiaDeg_eq_inertiaDeg_fiberCenter v hw,
    Ideal.inertiaDeg_eq_of_isMaximal p Q.asIdeal]
  exact (Nat.cast_injective (R := ℕ∞) dim).trans
    (congrArg (· * Module.finrank (IsLocalRing.ResidueField A) (B ⧸ Q.asIdeal))
      (fiberCenterOrder_eq hw))

theorem finrank_fiberCenterPow (hw : w.restrict F = v) (hwrat : w.IsRational)
    (_hvrat : v.IsRational) :
    Module.finrank (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ fiberCenterPow hw)
      = w.ramificationIndex F := by
  rw [finrank_fiberCenterPow_eq_mul hw,
    ((w.isRational_iff_restrict_and_inertiaDeg_one (F := F)).mp hwrat).2, mul_one]

variable (v) [HasPrincipalDivisors K F']

/-- The ramified prime power on the fibre and the unit ideal elsewhere. -/
def fiberIdeal (w : Place K F') : Ideal (integralClosureAt F' v) :=
  if hw : w.restrict F = v then fiberCenterPow hw else ⊤

omit [HasPrincipalDivisors K F'] [FiniteDimensional F F'] in
theorem fiberIdeal_of_mem {w : Place K F'} (hw : w.restrict F = v) :
    fiberIdeal v w = fiberCenterPow hw := dite_eq_left hw

omit [HasPrincipalDivisors K F'] [FiniteDimensional F F'] in
theorem fiberIdeal_of_notMem {w : Place K F'} (hw : ¬w.restrict F = v) :
    fiberIdeal v w = ⊤ := dite_eq_right hw

omit [HasPrincipalDivisors K F'] [FiniteDimensional F F'] in
theorem conductorIdeal_le_fiberIdeal (w : Place K F') :
    conductorIdeal (F' := F') v ≤ fiberIdeal v w := by
  unfold fiberIdeal
  split
  · rename_i h
    exact conductorIdeal_le_fiberCenterPow h
  · exact le_top

omit [HasPrincipalDivisors K F'] in
theorem isCoprime_fiberIdeal {w w' : Place K F'} (hne : w ≠ w') :
    IsCoprime (fiberIdeal v w) (fiberIdeal v w') := by
  unfold fiberIdeal
  split
  · rename_i h
    split
    · rename_i h'
      let P := fiberCenter F' v h
      let Q := fiberCenter F' v h'
      have distinct : P.asIdeal ≠ Q.asIdeal := fun eq =>
        hne (eq_of_fiberCenter_eq h h' (HeightOneSpectrum.ext eq))
      exact (Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne (P.isPrime.isMaximal P.ne_bot)
          (Q.isPrime.isMaximal Q.ne_bot) distinct)).pow
    · exact Ideal.isCoprime_iff_sup_eq.mpr (by rw [sup_top_eq])
  · exact Ideal.isCoprime_iff_sup_eq.mpr (by rw [top_sup_eq])

omit [HasPrincipalDivisors K F'] in
theorem count_normalizedFactors_conductorIdeal {w : Place K F'} (hw : w.restrict F = v) :
    (normalizedFactors (conductorIdeal (F' := F') v)).count (fiberCenter F' v hw).asIdeal
      = (fiberCenter F' v hw).asIdeal.ramificationIdx v.toValuationSubring := by
  let p := maximalIdeal v.toValuationSubring
  have : (fiberCenter F' v hw).asIdeal.LiesOver p := fiberCenter_liesOver hw
  exact (Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    p _ (conductorIdeal_ne_bot (F' := F') v)).symm

theorem conductorIdeal_eq_prod_fiber :
    conductorIdeal (F' := F') v = ∏ w ∈ v.fiber F', fiberIdeal v w := by
  classical
  let R := v.toValuationSubring
  let A := integralClosureAt F' v
  let p := IsLocalRing.maximalIdeal R
  let family (Q : Ideal A) := Q ^ Q.ramificationIdx R
  let e := v.fiberOverEquivPrimesOver (F' := F')
  rw [Place.fiber_eq_fiberOver, ← Finset.prod_coe_sort]
  calc
    _ = ∏ Q ∈ (p.primesOver A).toFinset, family Q :=
      Ideal.map_algebraMap_eq_finsetProd_pow (maximalIdeal_ne_bot v)
    _ = ∏ Q : p.primesOver A, family Q.val :=
      (Finset.prod_set_coe (s := p.primesOver A) (f := family)).symm
    _ = _ := by
      symm
      refine Fintype.prod_equiv e _ _ fun w => ?_
      have over := (mem_fiberOver v).mp w.property
      let Q := fiberCenter F' v over
      have : Q.asIdeal.IsPrime := Q.isPrime
      have : Q.asIdeal.LiesOver p := fiberCenter_liesOver over
      rw [fiberIdeal_of_mem v over]
      exact congrArg (fun m : ℕ => Q.asIdeal ^ m)
        (fiberCenterOrder_eq over)

omit [HasPrincipalDivisors K F'] in
private theorem prod_as_inf (s : Finset (Place K F')) :
    ∏ w ∈ s, fiberIdeal v w = ⨅ w ∈ s, fiberIdeal v w :=
  Ideal.prod_eq_iInf_of_pairwise_isCoprime fun _ _ _ _ h => isCoprime_fiberIdeal v h

omit [HasPrincipalDivisors K F'] in
theorem prod_fiberIdeal_le_of_subset {s t : Finset (Place K F')} (hst : s ⊆ t) :
    ∏ w ∈ t, fiberIdeal v w ≤ ∏ w ∈ s, fiberIdeal v w := by
  rw [prod_as_inf, prod_as_inf]
  exact le_iInf₂ fun w hw => iInf₂_le w (hst hw)

omit [HasPrincipalDivisors K F'] in
theorem conductorIdeal_le_prod_fiberIdeal (s : Finset (Place K F')) :
    conductorIdeal (F' := F') v ≤ ∏ w ∈ s, fiberIdeal v w := by
  rw [prod_as_inf]
  exact le_iInf₂ fun w _ => conductorIdeal_le_fiberIdeal v w

noncomputable scoped instance fiberIdealQuotientAlgebra (w : Place K F') :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberIdeal v w) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberIdeal v w))

noncomputable scoped instance prodFiberIdealQuotientAlgebra (s : Finset (Place K F')) :
    Algebra (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_prod_fiberIdeal v s))

omit [HasPrincipalDivisors K F'] in
/-- The CRT map with its action on representatives. -/
theorem fiberCRT (s : Finset (Place K F')) :
    ∃ e : (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w) ≃ₐ[IsLocalRing.ResidueField
      v.toValuationSubring] (∀ w : s, integralClosureAt F' v ⧸ fiberIdeal v w.val),
      ∀ x, e (Ideal.Quotient.mk _ x) = fun (w : s) => Ideal.Quotient.mk (fiberIdeal v w.val) x := by
  classical
  let J (w : s) := fiberIdeal v w.val
  have pair : Pairwise (Function.onFun IsCoprime J) :=
    fun _ _ ne => isCoprime_fiberIdeal v (Subtype.val_injective.ne ne)
  have meet : ∏ w ∈ s, fiberIdeal v w = ⨅ w : s, J w := by
    rw [prod_as_inf]
    exact le_antisymm (le_iInf fun w => iInf₂_le w.val w.property)
      (le_iInf₂ fun w hw => iInf_le J ⟨w, hw⟩)
  let splitRing := (Ideal.quotEquivOfEq meet).trans (Ideal.quotientInfRingEquivPiQuotient J pair)
  have reduce (x : integralClosureAt F' v) :
      splitRing (Ideal.Quotient.mk _ x) = fun w => Ideal.Quotient.mk (J w) x :=
    (congrArg (Ideal.quotientInfRingEquivPiQuotient J pair)
      (Ideal.quotEquivOfEq_mk meet x)).trans (Ideal.quotientInfRingEquivPiQuotient_mk_eq pair x)
  refine ⟨AlgEquiv.ofCommutes (e := splitRing) ?_, reduce⟩
  intro a
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
  exact reduce (algebraMap v.toValuationSubring (integralClosureAt F' v) r)

omit [HasPrincipalDivisors K F'] in
theorem finite_fiberIdeal (w : Place K F') :
    Module.Finite (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberIdeal v w) := by
  have : IsScalarTower v.toValuationSubring (IsLocalRing.ResidueField v.toValuationSubring)
      (integralClosureAt F' v ⧸ fiberIdeal v w) := IsScalarTower.of_algebraMap_eq' rfl
  exact finite_quotient_of_conductorLE v _

private theorem traceProduct {k ι : Type*} [Field k] [Fintype ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Module.Finite k (A i)]
    (x : ∀ i, A i) :
    Algebra.trace k (∀ i, A i) x = ∑ i, Algebra.trace k (A i) (x i) := by
  classical
  rw [Algebra.trace_apply, LinearMap.trace_pi_eq_sum_trace_proj_comp_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.trace_apply]
  apply congrArg (LinearMap.trace k (A i))
  apply LinearMap.ext
  intro y
  change x i * (LinearMap.single k A i y) i = x i * y
  rw [LinearMap.single_apply, Pi.single_eq_same]

omit [HasPrincipalDivisors K F'] in
theorem trace_mk_prod_fiberIdeal (c : integralClosureAt F' v) (s : Finset (Place K F')) :
    Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ ∏ w ∈ s, fiberIdeal v w)
        (Ideal.Quotient.mk (∏ w ∈ s, fiberIdeal v w) c)
      = ∑ w ∈ s,
          Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
            (integralClosureAt F' v ⧸ fiberIdeal v w)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  classical
  obtain ⟨e, reduce⟩ := fiberCRT v s
  let A (w : s) := integralClosureAt F' v ⧸ fiberIdeal v w.val
  have : ∀ w : s, Module.Finite (IsLocalRing.ResidueField v.toValuationSubring) (A w) :=
    fun w => finite_fiberIdeal v w.val
  rw [← Algebra.trace_eq_of_algEquiv e, reduce, traceProduct A]
  exact Finset.sum_coe_sort s (fun w => Algebra.trace
    (IsLocalRing.ResidueField v.toValuationSubring)
    (integralClosureAt F' v ⧸ fiberIdeal v w) (Ideal.Quotient.mk _ c))

/-- Equality of defining ideals transports any invariant of quotient algebras. -/
theorem invariant_congr {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {p : Ideal R} {I J : Ideal A}
    (invariant : ∀ (T : Type _) [CommRing T] [Algebra (R ⧸ p) T], T → R ⧸ p)
    (hI : p ≤ I.comap (algebraMap R A)) (hJ : p ≤ J.comap (algebraMap R A))
    (eq : I = J) (x : A) :
    let := Ideal.Quotient.algebraQuotientOfLEComap hI
    let := Ideal.Quotient.algebraQuotientOfLEComap hJ
    invariant (A ⧸ I) (Ideal.Quotient.mk I x) = invariant (A ⧸ J) (Ideal.Quotient.mk J x) := by
  cases eq
  rfl

theorem trace_mk_conductor_eq_sum_fiber (c : integralClosureAt F' v) :
    Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ conductorIdeal (F' := F') v)
        (Ideal.Quotient.mk (conductorIdeal (F' := F') v) c)
      = ∑ w ∈ v.fiber F',
          Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
            (integralClosureAt F' v ⧸ fiberIdeal v w)
            (Ideal.Quotient.mk (fiberIdeal v w) c) := by
  refine Eq.trans ?_ (trace_mk_prod_fiberIdeal v c (v.fiber F'))
  exact invariant_congr (fun A [_] [_] x => Algebra.trace _ A x) Ideal.le_comap_map
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_prod_fiberIdeal v (v.fiber F')))
    (conductorIdeal_eq_prod_fiber v) c

omit [HasPrincipalDivisors K F'] [FiniteDimensional F F'] in
theorem trace_mk_fiberIdeal_eq_trace_mk_fiberCenterPow [HasPrincipalDivisors K F']
    {w : Place K F'} (hw : w.restrict F = v) (c : integralClosureAt F' v) :
    Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
        (integralClosureAt F' v ⧸ fiberIdeal v w)
        (Ideal.Quotient.mk (fiberIdeal v w) c)
      = Algebra.trace (IsLocalRing.ResidueField v.toValuationSubring)
          (integralClosureAt F' v ⧸ fiberCenterPow hw)
          (Ideal.Quotient.mk (fiberCenterPow hw) c) := by
  exact invariant_congr (fun A [_] [_] x => Algebra.trace _ A x)
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberIdeal v w))
    (Ideal.map_le_iff_le_comap.mp (conductorIdeal_le_fiberCenterPow hw))
    (fiberIdeal_of_mem v hw) c

end Blocks

namespace Assembly

open _root_.AlgebraicCurve.Place
open Blocks

open FiberCenterResidueComparison

variable {v : Place K F}

omit [FiniteDimensional F F'] in
/-- A constant-valued residue identifies the scalar modulo the centre. -/
theorem sub_constant_mem_fiberCenter {w : Place K F'} (hw : w.restrict F = v)
    (c : integralClosureAt F' v) {a : K}
    (h : w.HasValue (algebraMap (integralClosureAt F' v) F' c) a) :
    c - algebraMap v.toValuationSubring (integralClosureAt F' v)
      (algebraMap K v.toValuationSubring a) ∈ (fiberCenter F' v hw).asIdeal := by
  have constant : toValuationSubringOfRestrictEq hw
      (algebraMap v.toValuationSubring (integralClosureAt F' v)
        (algebraMap K v.toValuationSubring a)) = algebraMap K w.toValuationSubring a := by
    apply Subtype.ext
    rw [coe_toValuationSubringOfRestrictEq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply v.toValuationSubring F F', w.coe_algebraMap,
      IsScalarTower.algebraMap_apply K F F',
      ← IsScalarTower.algebraMap_apply K v.toValuationSubring F]
  rw [← ker_residueOfCenter hw, RingHom.mem_ker, map_sub, sub_eq_zero,
    residueOfCenter_apply, residueOfCenter_apply, constant, w.residue_algebraMap]
  exact h.residue_eq

omit [FiniteDimensional F F'] in
theorem sub_algebraMap_evalAt_mem_fiberCenter {w : Place K F'} (hw : w.restrict F = v)
    (hwrat : w.IsRational) (c : integralClosureAt F' v) :
    c - algebraMap v.toValuationSubring (integralClosureAt F' v)
        (algebraMap K v.toValuationSubring
          (w.evalAt (algebraMap (integralClosureAt F' v) F' c)))
      ∈ (fiberCenter F' v hw).asIdeal := by
  have reg := forall_mem_of_restrict_eq hw c
  exact sub_constant_mem_fiberCenter hw c ⟨reg, (w.algebraMap_evalAt hwrat reg).symm⟩

variable [HasPrincipalDivisors K F']
local instance : DecidableEq (Place K F') := Classical.decEq _

theorem residue_trace_eq_sum_evalAt (hv : v.IsRational)
    (hrat : ∀ w ∈ v.fiber F', Place.IsRational w) (c : integralClosureAt F' v) :
    IsLocalRing.residue v.toValuationSubring
        (Algebra.trace v.toValuationSubring (integralClosureAt F' v) c)
      = ∑ w ∈ v.fiber F',
          w.ramificationIndex F
            • algebraMap K v.ResidueField
                (w.evalAt (algebraMap (integralClosureAt F' v) F' c)) := by
  refine (residue_trace_eq_trace_mk v c).trans ((trace_mk_conductor_eq_sum_fiber v c).trans ?_)
  refine Finset.sum_congr rfl fun w hw => ?_
  have over := Place.mem_fiber.mp hw
  have reduce := sub_algebraMap_evalAt_mem_fiberCenter over (hrat w hw) c
  refine (trace_mk_fiberIdeal_eq_trace_mk_fiberCenterPow v over c).trans
    ((trace_mk_fiberCenterPow over reduce).trans ?_)
  rw [finrank_fiberCenterPow over (hrat w hw) hv, v.residue_algebraMap]

end Assembly

end AlgebraicCurve.Place.ResidueTrace
