/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Topology.Path
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.RingTheory.Valuation.Discrete.RankOne

import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Complete
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Integral approximation in the adic completion

Use density of the fraction field to approximate inside the closed unit ball.
Mathlib's integral approximation then replaces the fraction by a global
integer. Reduction modulo powers and the Chinese remainder theorem make the
choice simultaneous at any finite set of distinct places.
-/

@[expose] public section

namespace IsDedekindDomain.HeightOneSpectrum

open scoped WithZero
open IsLocalRing

lemma exists_ofAdd_natCast_of_le_one {x : ℤᵐ⁰} (hx : x ≠ 0) (hle : x ≤ 1) :
    ∃ k : ℕ, ↑(Multiplicative.ofAdd (-(k : ℤ))) = x := by
  have h : 0 ≤ -WithZero.log x := by
    rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]
    exact hle
  refine ⟨(-WithZero.log x).toNat, ?_⟩
  change WithZero.exp (-(((-WithZero.log x).toNat : ℕ) : ℤ)) = x
  rw [Int.toNat_of_nonneg h, neg_neg, WithZero.exp_log hx]

lemma exists_ofAdd_natCast_lt {x : ℤᵐ⁰} (hx : x ≠ 0) :
    ∃ k : ℕ, ↑(Multiplicative.ofAdd (-(k : ℤ))) < x :=
  WithZero.exists_exp_neg_natCast_lt hx

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsDedekindDomain A] (v : HeightOneSpectrum A)

lemma ne_zero_of_some_le_intValuation {a : A} {m : Multiplicative ℤ}
    (h : ↑m ≤ v.intValuation a) : a ≠ 0 :=
  fun ha ↦ WithZero.coe_ne_zero (le_antisymm
    (h.trans_eq ((congrArg v.intValuation ha).trans (map_zero _))) zero_le)

lemma emultiplicity_eq_of_valuation_eq_ofAdd {a : A} {k : ℕ}
    (hv : v.intValuation a = ↑(Multiplicative.ofAdd (-(k : ℤ)))) :
    emultiplicity v.asIdeal (Ideal.span {a}) = k :=
  le_antisymm (v.exp_le_intValuation_iff_emultiplicity_le.mp hv.ge)
    (v.intValuation_le_exp_iff_le_emultiplicity.mp hv.le)

/-- The stronger strict inequality in Mathlib allows arbitrary nonzero precision. -/
lemma exists_adicValued_mul_sub_le {a b : A} {γ : ℤᵐ⁰} (hγ : γ ≠ 0)
    (_hle : γ ≤ v.intValuation a) (h : v.intValuation b ≤ v.intValuation a) :
    ∃ y, v.intValuation (y * a - b) ≤ γ := by
  obtain ⟨y, hy⟩ := v.exists_intValuation_mul_sub_lt h (WithZero.unzero hγ)
  refine ⟨y, ?_⟩
  rw [Valuation.map_sub_swap]
  exact hy.le.trans_eq (WithZero.coe_unzero hγ)

local notation "E" => v.adicCompletion K
local notation "O" => v.adicCompletionIntegers K
local notation "w" => (Valued.v : Valuation E ℤᵐ⁰)

instance : Valuation.IsRankOneDiscrete w := by
  have : IsCyclic (w).valueGroup := by rw [adicCompletion_valueGroup_eq]; infer_instance
  have : Nontrivial (w).valueGroup := by rw [adicCompletion_valueGroup_eq]; infer_instance
  exact Valuation.IsRankOneDiscrete.mk' w

private theorem value_image (z : K) : w (algebraMap K E z) = v.valuation K z := by
  rw [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
    valuedAdicCompletion_eq_valuation']

private theorem exists_close_fraction (x : E) (r : ℤᵐ⁰) (hr : 0 < r) :
    ∃ z : K, w (algebraMap K E z - x) < r := by
  obtain ⟨t, ht⟩ := valuedAdicCompletion_surjective K v r
  have ht' : (w).restrict t ≠ 0 :=
    (w).restrict_eq_zero_iff.not.mpr (fun h ↦ hr.ne' (ht.symm.trans h))
  have hball : {y : E | w (y - x) < r} ∈ nhds x := by
    refine Valued.mem_nhds.mpr ⟨Units.mk0 ((w).restrict t) ht', fun y hy ↦ ?_⟩
    change (w).restrict (y - x) < (w).restrict t at hy
    exact ((w).restrict_lt_iff.mp hy).trans_eq ht
  exact (denseRange_algebraMap (K := K) (v := v)).mem_nhds hball

theorem exists_adicValued_sub_lt_of_adicCompletionInteger (x : O) (γ : ℤᵐ⁰ˣ) :
    ∃ a : A, w ((algebraMap A K a : E) - x.val) < γ.val := by
  obtain ⟨z, hz⟩ := exists_close_fraction K v x.val (min γ.val 1)
    (lt_min (pos_iff_ne_zero.mpr γ.ne_zero) zero_lt_one)
  have hint : v.valuation K z ≤ 1 := by
    rw [← value_image K v z]
    have h := ((w).map_add (algebraMap K E z - x.val) x.val).trans
      (max_le (hz.le.trans (min_le_right _ _)) x.property)
    rwa [sub_add_cancel] at h
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hint γ
  have hdiff : w ((algebraMap A K a : E) - algebraMap K E z) < γ.val := by
    change w (algebraMap A E a - algebraMap K E z) < γ.val
    rw [IsScalarTower.algebraMap_apply A K E, ← map_sub, value_image]
    exact ha
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel _ (algebraMap K E z) _]
  exact (w).map_add_lt hdiff (lt_of_lt_of_le hz (min_le_left _ _))

lemma exists_adicValued_sub_lt_of_adicValued_le_one {x : WithVal (v.valuation K)}
    (γ : ℤᵐ⁰ˣ) (hx : Valued.v x ≤ 1) :
    ∃ a : A, w ((algebraMap A K a : E) - (x : E)) < γ.val := by
  have h : (x : E) ∈ v.adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers, adicCompletion.valued_ofCompletion_apply,
      Valued.valuedCompletion_apply]
    exact hx
  exact exists_adicValued_sub_lt_of_adicCompletionInteger K v ⟨x, h⟩ γ

theorem denseRange_of_integerAlgebraMap : DenseRange (algebraMap A O) := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨T, hT, hsub⟩ := (mem_nhds_subtype _ _ _).mp hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hT
  obtain ⟨t, ht⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (.ofClass w) γ.val
  have ht' : w t ≠ 0 :=
    (w).restrict_eq_zero_iff.not.mp (fun h ↦ γ.ne_zero (ht.symm.trans h))
  obtain ⟨a, ha⟩ := exists_adicValued_sub_lt_of_adicCompletionInteger K v x
    (Units.mk0 (w t) ht')
  refine ⟨algebraMap A O a, hsub (hγ ?_), ⟨a, rfl⟩⟩
  change (w).restrict ((algebraMap A K a : E) - x.val) < γ.val
  rw [← ht]
  exact (w).restrict_lt_iff.mpr ha

theorem closureAlgebraMapIntegers_eq_integers :
    closure (algebraMap A E).range = SetLike.coe O := by
  apply Set.Subset.antisymm
  · exact closure_minimal (by
      rintro _ ⟨a, rfl⟩
      exact (algebraMap A O a).property) (Valued.isClosed_valuationSubring _)
  · intro x hx
    have h := denseRange_of_integerAlgebraMap K v ⟨x, hx⟩
    rw [closure_subtype, ← Set.range_comp'] at h
    exact h

/-- The prime of the completion corresponding to the chosen place. -/
noncomputable abbrev completionIdeal : Ideal O := maximalIdeal O

lemma mem_completionIdeal_iff (x : O) : x ∈ completionIdeal K v ↔ w x.val < 1 :=
  Valuation.mem_maximalIdeal_iff E w

lemma algebraMap_completionIntegers (x : A) :
    (algebraMap A O x : E) = algebraMap A E x := rfl

private theorem reduction_value (a : A) : w (algebraMap A O a : E) = v.intValuation a := by
  rw [algebraMap_completionIntegers, IsScalarTower.algebraMap_apply A K E,
    value_image, valuation_of_algebraMap]

instance : (v.completionIdeal K).LiesOver v.asIdeal := by
  constructor
  ext a
  change a ∈ v.asIdeal ↔ algebraMap A O a ∈ completionIdeal K v
  rw [mem_completionIdeal_iff, reduction_value, ← v.valuation_of_algebraMap (K := K),
    valuation_lt_one_iff_mem]

/-- Reduction of a global integer at the chosen place. -/
noncomputable def ResidueFieldToCompletionResidueField :
    A ⧸ v.asIdeal →+* ResidueField O :=
  algebraMap (A ⧸ v.asIdeal) (O ⧸ completionIdeal K v)

/-- The image of every residue class has a global representative by approximation at radius one. -/
noncomputable def ResidueFieldEquivCompletionResidueField :
    A ⧸ v.asIdeal ≃+* ResidueField O := by
  refine RingEquiv.ofBijective (ResidueFieldToCompletionResidueField K v) ?_
  constructor
  · have h := Ideal.over_def (completionIdeal K v) v.asIdeal
    exact Ideal.quotientMap_injective' (f := algebraMap A O) (I := completionIdeal K v)
      (J := v.asIdeal) (H := h.le) h.ge
  · intro y
    obtain ⟨z, rfl⟩ := residue_surjective y
    obtain ⟨a, ha⟩ := exists_adicValued_sub_lt_of_adicCompletionInteger K v z 1
    refine ⟨Ideal.Quotient.mk v.asIdeal a, ?_⟩
    change Ideal.Quotient.mk (completionIdeal K v) (algebraMap A O a) =
      Ideal.Quotient.mk (completionIdeal K v) z
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ((mem_completionIdeal_iff K v _).mpr ha)

theorem inertiaDeg_asIdeal_completionIdeal : (completionIdeal K v).inertiaDeg A = 1 := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal]
  let e := AlgEquiv.ofBijective (Algebra.ofId (A ⧸ v.asIdeal) (O ⧸ completionIdeal K v))
    (ResidueFieldEquivCompletionResidueField K v).bijective
  exact e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)

/-- Choose a single global representative by the product of the reductions
modulo the indicated prime powers. -/
theorem exists_forall_adicValued_sub_lt {ι : Type*} (s : Finset ι)
    (e : ι → ℤᵐ⁰ˣ) (valuation : ι → HeightOneSpectrum A)
    (injective : Function.Injective valuation)
    (x : (i : ι) → (valuation i).adicCompletionIntegers K) :
    ∃ a : A, ∀ i ∈ s, Valued.v ((algebraMap A K a) - (x i).val) < (e i).val := by
  classical
  choose n hn using fun i : s ↦ WithZero.exists_exp_neg_natCast_lt (e i).ne_zero
  choose b hb using fun i : s ↦
    exists_adicValued_sub_lt_of_adicCompletionInteger K (valuation i) (x i) (e i)
  let P (i : s) := (valuation i).asIdeal ^ n i
  have cop : Pairwise (fun i j ↦ IsCoprime (P i) (P j)) := by
    intro i j hij
    refine IsCoprime.pow (Ideal.isCoprime_of_isMaximal ?_)
    exact fun h ↦ hij (Subtype.ext (injective (HeightOneSpectrum.ext h)))
  obtain ⟨q, hq⟩ := (Ideal.quotientInfRingEquivPiQuotient P cop).surjective
    (fun i ↦ Ideal.Quotient.mk (P i) (b i))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Ideal.quotientInfRingEquivPiQuotient_mk_eq] at hq
  refine ⟨a, ?_⟩
  intro i hi
  let j : s := ⟨i, hi⟩
  have hdiff : a - b j ∈ P j := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (congrFun hq j)
  have hsmall := ((valuation i).intValuation_le_pow_iff_mem (a - b j) (n j)).mpr hdiff
  rw [← reduction_value K (valuation i), algebraMap_completionIntegers, map_sub] at hsmall
  change Valued.v (algebraMap A ((valuation i).adicCompletion K) a - (x i).val) < (e i).val
  rw [← sub_add_sub_cancel _ (algebraMap A ((valuation i).adicCompletion K) (b j)) _]
  exact Valuation.map_add_lt _ (hsmall.trans_lt (hn j)) (hb j)

namespace adicCompletion

/-- First clear one denominator in the global ring. -/
private lemma clear_denominator (y : E) :
    ∃ d ∈ nonZeroDivisors A, algebraMap A K d • y ∈ v.adicCompletionIntegers K := by
  obtain ⟨d, hd, hdy⟩ := mul_nonZeroDivisor_mem_adicCompletionIntegers v y
  refine ⟨d, hd, ?_⟩
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm]
  exact hdy

lemma eq_mul_nonZeroDivisor_inv_adicCompletionIntegers (v : HeightOneSpectrum A)
    (x : v.adicCompletion K) :
    ∃ a ∈ nonZeroDivisors A, ∃ b ∈ v.adicCompletionIntegers K,
      x = (algebraMap A K a)⁻¹ • b := by
  obtain ⟨d, hd, h⟩ := clear_denominator K v x
  have nz : algebraMap A K d ≠ 0 :=
    IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors K (fun _ ↦ id) hd
  exact ⟨d, hd, _, h, (inv_smul_smul₀ nz x).symm⟩

lemma eq_mul_pi_adicCompletionIntegers {ι : Type*} [Finite ι]
    (p : ι → HeightOneSpectrum A) (x : (i : ι) → (p i).adicCompletion K) :
    ∃ k : K, ∃ y ∈ Set.pi Set.univ (fun i ↦ ((p i).adicCompletionIntegers K).carrier),
      x = k • y := by
  classical
  let := Fintype.ofFinite ι
  choose d hd h using fun i ↦ clear_denominator K (p i) (x i)
  let D := ∏ i, d i
  have hD : D ∈ nonZeroDivisors A := prod_mem fun i _ ↦ hd i
  have nz : algebraMap A K D ≠ 0 :=
    IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors K (fun _ ↦ id) hD
  refine ⟨(algebraMap A K D)⁻¹, algebraMap A K D • x, ?_, (inv_smul_smul₀ nz x).symm⟩
  intro i _
  obtain ⟨c, hc⟩ := (show d i ∣ D from Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  change algebraMap A K D • x i ∈ (p i).adicCompletionIntegers K
  rw [hc, mul_comm, map_mul, mul_smul, Algebra.smul_def (algebraMap A K c),
    ← IsScalarTower.algebraMap_apply]
  exact mul_mem (algebraMap A ((p i).adicCompletionIntegers K) c).property (h i)

instance : IsDiscreteValuationRing O :=
  Valuation.valuationSubring_isDiscreteValuationRing w

open scoped Valued in
instance : IsDiscreteValuationRing (𝒪[v.adicCompletion K]) :=
  inferInstanceAs (IsDiscreteValuationRing O)

private theorem uniformizer_of_value {π : O}
    (hπ : w π.val = ↑(Multiplicative.ofAdd (-1 : ℤ))) :
    (w).IsUniformizer π.val := by
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (valuedAdicCompletion_surjective K v)]
  exact hπ

theorem exists_uniformizer (v : HeightOneSpectrum A) :
    ∃ π : v.adicCompletionIntegers K, Valued.v π.val = ↑(Multiplicative.ofAdd (-1 : ℤ)) := by
  obtain ⟨a, ha⟩ := valuedAdicCompletion_surjective K v (WithZero.exp (-1 : ℤ))
  have h : a ∈ v.adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers, ha, ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact neg_nonpos.mpr zero_le_one
  exact ⟨⟨a, h⟩, ha⟩

variable {K} in
theorem uniformizer_ne_zero {v : HeightOneSpectrum A} {π : v.adicCompletionIntegers K}
    (hπ : Valued.v π.val = ↑(Multiplicative.ofAdd (-1 : ℤ))) : π ≠ 0 :=
  fun h ↦ (uniformizer_of_value K v hπ).ne_zero (congrArg Subtype.val h)

variable {K} in
theorem uniformizer_not_isUnit {π : O} (hπ : w π.val = ↑(Multiplicative.ofAdd (-1 : ℤ))) :
    ¬ IsUnit π :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr
    (uniformizer_of_value K v hπ).is_generator |>.not_isUnit

theorem maximalIdeal_eq_span_uniformizer {π : O}
    (hπ : w π.val = ↑(Multiplicative.ofAdd (-1 : ℤ))) :
    maximalIdeal O = Ideal.span {π} :=
  (uniformizer_of_value K v hπ).is_generator

theorem eq_pow_uniformizer_mul_unit {x : O} (hx : x ≠ 0)
    {π : O} (hπ : w π.val = ↑(Multiplicative.ofAdd (-1 : ℤ))) :
    ∃ (n : ℕ) (u : Oˣ), x = π ^ n * u := by
  have irr := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr
    (maximalIdeal_eq_span_uniformizer K v hπ)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx irr
  exact ⟨n, u, hu.trans (mul_comm _ _)⟩

lemma mem_completionIdeal_pow {n : ℕ} (x : O) :
    x ∈ (v.completionIdeal K) ^ n ↔ w x.val ≤ ↑(Multiplicative.ofAdd (-(n : ℤ))) := by
  obtain ⟨π, hπ⟩ := exists_uniformizer K v
  have hpow : w ((π ^ n : O) : E) = WithZero.exp (-(n : ℤ)) := by
    change w (π.val ^ n) = _
    rw [map_pow, hπ]
    change WithZero.exp (-1 : ℤ) ^ n = _
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  open ValuationTheory.DiscreteValuationField in
  have h := Valuation.mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
    w (x := x) (pi := π) (uniformizer_of_value K v hπ) n
  erw [hpow] at h
  exact h

end adicCompletion

lemma mem_completionIdeal_iff' (x : O) :
    x ∈ completionIdeal K v ↔ w x.val ≤ ↑(Multiplicative.ofAdd (-(1 : ℤ))) := by
  simpa only [pow_one, Nat.cast_one] using adicCompletion.mem_completionIdeal_pow K v (n := 1) x

lemma completionIdeal_ne_bot : completionIdeal K v ≠ ⊥ :=
  IsDiscreteValuationRing.not_a_field O

end IsDedekindDomain.HeightOneSpectrum
