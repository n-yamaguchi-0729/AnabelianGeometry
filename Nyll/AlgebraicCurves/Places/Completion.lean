/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.ValuedFieldTheory.Valuation.Completion.DVFEmbedding
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.RealPower
import Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import StacksFrontier.RingTheory.Henselian.Criteria
import StacksFrontier.RingTheory.Valuation.Extension.HenselianIntegralClosure

/-!
# Completions of places

Use the discrete valuation field embedding for the map of completions.
Density recovers the valuation law and functoriality. For an algebraic
extension the integral closure is itself a valuation ring by henselianity,
and agreement on the base then identifies it with the upstairs integers.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero MonoidWithZeroHom

namespace AlgebraicCurve.Place

section AdicCompletion

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

/-- Complete the ambient field at the height-one prime of the valuation ring. -/
abbrev adicCompletion : Type _ := V.heightOneSpectrum.adicCompletion F

/-- The valuation ring of the completed field. -/
abbrev adicCompletionIntegers : ValuationSubring V.adicCompletion :=
  V.heightOneSpectrum.adicCompletionIntegers F

/-- The adic valuation as a discrete valued field. -/
abbrev asDVF : ValuationTheory.DiscreteValuationField.DVF.{_, 0} F where
  ValueGroup := ℤᵐ⁰
  valuation := V.adicValuation
  instRankOneDiscrete := V.adicValuation_isRankOneDiscrete

end AdicCompletion

section WithValLevel

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

theorem adicValuation_algebraMap_eq_one (x : F) :
    W.adicValuation (algebraMap F F' x)
      = (W.restrict F).adicValuation x ^ W.ramificationIndex F := by
  rcases eq_or_ne x 0 with rfl | nz
  · rw [map_zero, map_zero, map_zero, zero_pow (W.ramificationIndex_pos (F := F)).ne']
  rw [W.adicValuation_eq_exp_neg_ord ((map_ne_zero (algebraMap F F')).mpr nz),
    (W.restrict F).adicValuation_eq_exp_neg_ord nz, W.ord_restrict,
    ← exp_nsmul, nsmul_eq_mul, mul_neg]

theorem valued_withValMapAlgebraMap
    (x : WithVal ((W.restrict F).heightOneSpectrum.valuation F)) :
    Valued.v (WithVal.map ((W.restrict F).heightOneSpectrum.valuation F)
      (W.heightOneSpectrum.valuation F') (algebraMap F F') x)
        = Valued.v x ^ W.ramificationIndex F := by
  exact adicValuation_algebraMap_eq_one F W x.ofVal

theorem dvfExtension :
    (asDVF (W.restrict F)).valuation.HasExtension (asDVF W).valuation := by
  refine ⟨Valuation.isEquiv_iff_val_le_one.mpr ?_⟩
  intro x
  exact ((W.restrict F).mem_iff_adicValuation_le_one (f := x)).symm.trans
    (W.mem_iff_adicValuation_le_one (f := algebraMap F F' x))

theorem uniformContinuous_withValMapAlgebraMap :
    UniformContinuous (WithVal.map ((W.restrict F).heightOneSpectrum.valuation F)
      (W.heightOneSpectrum.valuation F') (algebraMap F F')) := by
  have := dvfExtension F W
  exact ValuationTheory.DiscreteValuationField.DVF.withValMap_uniformContinuous
    (asDVF (W.restrict F)) (asDVF W)

end WithValLevel

section CompletionComap

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

/-- Transport the valued field embedding to the adic models of the completions. -/
def kw_ffgc_adicCompletionComap : (W.restrict F).adicCompletion →+* W.adicCompletion :=
  have := dvfExtension F W
  let m := ValuationTheory.DiscreteValuationField.DVF.completionMap
    (asDVF (W.restrict F)) (asDVF W)
  let source := HeightOneSpectrum.adicCompletion.equiv F (W.restrict F).heightOneSpectrum
  let target := HeightOneSpectrum.adicCompletion.equiv F' W.heightOneSpectrum
  target.symm.toRingHom.comp (m.comp source.toRingHom)

theorem continuous_adicCompletionComap :
    Continuous (kw_ffgc_adicCompletionComap F W) := by
  let φ := WithVal.map ((W.restrict F).heightOneSpectrum.valuation F)
    (W.heightOneSpectrum.valuation F') (algebraMap F F')
  change Continuous (fun x : (W.restrict F).adicCompletion =>
    (HeightOneSpectrum.adicCompletion.ofCompletion
      (UniformSpace.Completion.map φ (HeightOneSpectrum.adicCompletion.toCompletion x)) :
      W.adicCompletion))
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion F' _).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion F _))

theorem adicCompletionComap_coe
    (x : WithVal ((W.restrict F).heightOneSpectrum.valuation F)) :
    kw_ffgc_adicCompletionComap F W (x : (W.restrict F).adicCompletion)
      = (WithVal.map ((W.restrict F).heightOneSpectrum.valuation F)
          (W.heightOneSpectrum.valuation F') (algebraMap F F') x : W.adicCompletion) :=
  by
    have := dvfExtension F W
    exact congrArg HeightOneSpectrum.adicCompletion.ofCompletion
      (ValuationTheory.DiscreteValuationField.DVF.completionMap_coe
        (asDVF (W.restrict F)) (asDVF W) x)

open WithZeroTopology in
theorem valued_adicCompletionComap (x : (W.restrict F).adicCompletion) :
    Valued.v (kw_ffgc_adicCompletionComap F W x)
      = Valued.v x ^ W.ramificationIndex F := by
  let v := (W.restrict F).heightOneSpectrum
  have dense := HeightOneSpectrum.denseRange_algebraMap F v
  have up := Valued.continuous_valuation_of_surjective
    (W.heightOneSpectrum.valuedAdicCompletion_surjective F')
  have down := Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective F)
  refine congrFun (dense.equalizer (up.comp (continuous_adicCompletionComap F W))
    (down.pow (W.ramificationIndex F)) ?_) x
  funext a
  change Valued.v (kw_ffgc_adicCompletionComap F W (algebraMap F (W.restrict F).adicCompletion a)) =
    Valued.v (algebraMap F (W.restrict F).adicCompletion a) ^ W.ramificationIndex F
  have e : kw_ffgc_adicCompletionComap F W (algebraMap F (W.restrict F).adicCompletion a) =
      algebraMap F' W.adicCompletion (algebraMap F F' a) :=
    adicCompletionComap_coe F W (WithVal.toVal (v.valuation F) a)
  erw [e, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact adicValuation_algebraMap_eq_one F W a

end CompletionComap

section IntegerComap

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

theorem adicCompletionComap_mem_iff (x : (W.restrict F).adicCompletion) :
    kw_ffgc_adicCompletionComap F W x ∈ W.adicCompletionIntegers ↔
      x ∈ (W.restrict F).adicCompletionIntegers := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers,
    valued_adicCompletionComap]
  exact pow_le_one_iff_of_nonneg zero_le (W.ramificationIndex_pos (F := F)).ne'

theorem adicCompletionComap_mem_integers
    {x : (W.restrict F).adicCompletion} (hx : x ∈ (W.restrict F).adicCompletionIntegers) :
    kw_ffgc_adicCompletionComap F W x ∈ W.adicCompletionIntegers := by
  exact (adicCompletionComap_mem_iff F W x).mpr hx

/-- The induced map of valuation rings of the completed fields. -/
def kw_ffgc_adicCompletionComapIntegers :
    (W.restrict F).adicCompletionIntegers →+* W.adicCompletionIntegers :=
  ((kw_ffgc_adicCompletionComap F W).comp
    (algebraMap (W.restrict F).adicCompletionIntegers (W.restrict F).adicCompletion)).codRestrict
    W.adicCompletionIntegers (fun x => adicCompletionComap_mem_integers F W x.property)

@[simp]
theorem adicCompletionComapIntegers_coe
    (x : (W.restrict F).adicCompletionIntegers) :
    (kw_ffgc_adicCompletionComapIntegers F W x : W.adicCompletion)
      = kw_ffgc_adicCompletionComap F W (x : (W.restrict F).adicCompletion) := rfl

theorem adicCompletionComapIntegers_injective :
    Function.Injective (kw_ffgc_adicCompletionComapIntegers F W) := by
  exact fun _ _ eq => Subtype.ext
    ((kw_ffgc_adicCompletionComap F W).injective (congrArg Subtype.val eq))

end IntegerComap

section CompletionAlgebra

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

scoped instance kw_ffgc_algebraAdicCompletionComap :
    Algebra (W.restrict F).adicCompletion W.adicCompletion :=
  (kw_ffgc_adicCompletionComap F W).toAlgebra

theorem algebraMap_adicCompletionComap_eq :
    algebraMap (W.restrict F).adicCompletion W.adicCompletion
      = kw_ffgc_adicCompletionComap F W := rfl

scoped instance kw_ffgc_algebraAdicCompletionComapIntegers :
    Algebra (W.restrict F).adicCompletionIntegers W.adicCompletionIntegers :=
  (kw_ffgc_adicCompletionComapIntegers F W).toAlgebra

scoped instance kw_ffgc_algebraAdicCompletionIntegersToCompletion :
    Algebra (W.restrict F).adicCompletionIntegers W.adicCompletion :=
  Algebra.compHom W.adicCompletion
    (algebraMap (W.restrict F).adicCompletionIntegers (W.restrict F).adicCompletion)

instance kw_ffgc_isScalarTower_integersCompletionCompletion :
    IsScalarTower (W.restrict F).adicCompletionIntegers
      (W.restrict F).adicCompletion W.adicCompletion :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance kw_ffgc_isScalarTower_integersIntegersCompletion :
    IsScalarTower (W.restrict F).adicCompletionIntegers
      W.adicCompletionIntegers W.adicCompletion :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end CompletionAlgebra

section SpectralSetup

open scoped Valued NNReal WithZero

open WithZeroMulInt Valuation.IsRankOneDiscrete

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : Place K F)

/-- Rank-one structure on the adic completion. -/
@[implicit_reducible]
noncomputable def kw_ffgc_rankOne_adicCompletion :
    (Valued.v : Valuation V.adicCompletion ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (one_lt_two (α := ℝ≥0))

theorem norm_adicCompletion_eq_toNNReal (x : V.adicCompletion) :
    let := kw_ffgc_rankOne_adicCompletion V
    ‖x‖ = (WithZeroMulInt.toNNReal (two_ne_zero) (Valued.v x) : ℝ) := by
  intro rank
  have e := valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
    (V.heightOneSpectrum.valuedAdicCompletion_surjective F) x
  exact congrArg (fun a => (WithZeroMulInt.toNNReal two_ne_zero a : ℝ)) e

end SpectralSetup

section AbsoluteValue

open scoped Valued NNReal WithZero

open WithZeroMulInt Valuation.IsRankOneDiscrete

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

/-- Normalize by the positive reciprocal of the ramification index. -/
noncomputable def kw_ffgc_absoluteValue : AbsoluteValue W.adicCompletion ℝ :=
  let := kw_ffgc_rankOne_adicCompletion W
  AbsoluteValue.nonarchimedeanRpow (NormedField.toAbsoluteValue W.adicCompletion)
    (fun x y => Valuation.norm_add_le Valued.v x y) ((W.ramificationIndex F : ℝ))⁻¹
    (inv_pos.mpr (Nat.cast_pos.mpr (W.ramificationIndex_pos (F := F))))

theorem absoluteValue_adicCompletionComap (c : (W.restrict F).adicCompletion) :
    let := kw_ffgc_rankOne_adicCompletion (W.restrict F)
    kw_ffgc_absoluteValue F W
      (algebraMap (W.restrict F).adicCompletion W.adicCompletion c) = ‖c‖ := by
  intro rank
  let := kw_ffgc_rankOne_adicCompletion W
  have power : ‖kw_ffgc_adicCompletionComap F W c‖ = ‖c‖ ^ W.ramificationIndex F := by
    rw [norm_adicCompletion_eq_toNNReal, valued_adicCompletionComap,
      norm_adicCompletion_eq_toNNReal, map_pow, NNReal.coe_pow]
  change ‖kw_ffgc_adicCompletionComap F W c‖ ^ ((W.ramificationIndex F : ℝ))⁻¹ = ‖c‖
  rw [power]
  exact Real.pow_rpow_inv_natCast (norm_nonneg c) (W.ramificationIndex_pos (F := F)).ne'

/-- Compare a prolongation with the Stacks integral closure before passing to subtypes. -/
private theorem integralInProlongation {A B : Type*} [Field A] [Field B]
    [Algebra A B] [Algebra.IsAlgebraic A B] (V : ValuationSubring A)
    [HenselianLocalRing V] [Algebra V B] [IsScalarTower V A B] (U : ValuationSubring B)
    [Algebra V U] [IsScalarTower V U B] [IsIntegrallyClosed U]
    (over : ∀ a, algebraMap A B a ∈ U ↔ a ∈ V) {x : B} (hx : x ∈ U) : IsIntegral V x := by
  have : Algebra.IsAlgebraic V A := IsLocalization.isAlgebraic A (nonZeroDivisors V)
  have : Algebra.IsAlgebraic V B := Algebra.IsAlgebraic.trans V A B
  have : FaithfulSMul V B := (faithfulSMul_iff_algebraMap_injective V B).mpr (by
    rw [IsScalarTower.algebraMap_eq V A B]
    exact (algebraMap A B).injective.comp V.subtype_injective)
  let T := ValuationRing.integralClosureValuationSubring V B
  have incl : T ≤ U := by
    intro b hb
    have h : IsIntegral V b := hb
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral U b from h.tower_top)
    exact r.property
  have eq : T = U := by
    refine ValuationSubring.eq_of_le_of_comap_eq (K := A) incl (SetLike.ext fun a => ?_)
    refine ⟨fun h => incl h, fun h => ?_⟩
    let r : V := ⟨a, (over a).mp h⟩
    have mem : algebraMap V B r ∈ T := isIntegral_algebraMap
    rw [IsScalarTower.algebraMap_apply V A B] at mem
    exact mem
  exact (show x ∈ T from eq.symm ▸ hx)

theorem isIntegral_adicCompletionIntegers_of_algebraic
    [Algebra.IsAlgebraic (W.restrict F).adicCompletion W.adicCompletion]
    (x : W.adicCompletionIntegers) :
    IsIntegral (W.restrict F).adicCompletionIntegers x := by
  let V := (W.restrict F).adicCompletionIntegers
  have : IsAdicComplete (maximalIdeal V) V :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
  have : HenselianLocalRing V := henselianLocalRing_of_isAdicComplete_maximalIdeal V
  have : IsIntegrallyClosed W.adicCompletionIntegers :=
    Valuation.Integers.isIntegrallyClosed (HeightOneSpectrum.adicCompletionIntegers.integers
      (K := F') (v := W.heightOneSpectrum))
  let i := IsScalarTower.toAlgHom V W.adicCompletionIntegers W.adicCompletion
  apply (isIntegral_algHom_iff i Subtype.val_injective).mp
  exact integralInProlongation V W.adicCompletionIntegers
    (adicCompletionComap_mem_iff F W) x.property

theorem isIntegralClosure_adicCompletionIntegers
    [Algebra.IsAlgebraic (W.restrict F).adicCompletion W.adicCompletion] :
    IsIntegralClosure W.adicCompletionIntegers (W.restrict F).adicCompletionIntegers
      W.adicCompletion := by
  have : Algebra.IsIntegral (W.restrict F).adicCompletionIntegers W.adicCompletionIntegers :=
    ⟨isIntegral_adicCompletionIntegers_of_algebraic F W⟩
  have : IsIntegrallyClosed W.adicCompletionIntegers :=
    Valuation.Integers.isIntegrallyClosed (HeightOneSpectrum.adicCompletionIntegers.integers
      (K := F') (v := W.heightOneSpectrum))
  exact IsIntegralClosure.of_isIntegrallyClosed W.adicCompletionIntegers
    (W.restrict F).adicCompletionIntegers W.adicCompletion

end AbsoluteValue

section ClosedAdjoin

open scoped Valued NNReal WithZero

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

instance kw_ffgc_continuousSMul_adicCompletionComap :
    ContinuousSMul (W.restrict F).adicCompletion W.adicCompletion :=
  continuousSMul_of_algebraMap _ _ (continuous_adicCompletionComap F W)

end ClosedAdjoin

open scoped Valued WithZero

section FiniteDimensional

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

theorem adicCompletionComap_algebraMap_algebraMap (c : F) :
    algebraMap F' W.adicCompletion (algebraMap F F' c)
      = algebraMap (W.restrict F).adicCompletion W.adicCompletion
          (algebraMap F (W.restrict F).adicCompletion c) := by
  exact (adicCompletionComap_coe F W
    (WithVal.toVal ((W.restrict F).heightOneSpectrum.valuation F) c)).symm

theorem algebraMap_smul_algebraMap (c : F) (b : F') :
    algebraMap F (W.restrict F).adicCompletion c • algebraMap F' W.adicCompletion b
      = algebraMap F' W.adicCompletion (c • b) := by
  simp only [Algebra.smul_def, map_mul, adicCompletionComap_algebraMap_algebraMap]

/-- Linear combination of the images of a field basis in the completion. -/
def kw_ffgc_completionLinearCombination {ι : Type*} [Fintype ι] (b : Module.Basis ι F F') :
    (ι → (W.restrict F).adicCompletion)
      →ₗ[(W.restrict F).adicCompletion] W.adicCompletion :=
  Fintype.linearCombination _ (algebraMap F' W.adicCompletion ∘ b)

theorem denseRange_completionLinearCombination {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F F') :
    DenseRange (kw_ffgc_completionLinearCombination F W b) := by
  refine (HeightOneSpectrum.denseRange_algebraMap F' W.heightOneSpectrum).mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨algebraMap F (W.restrict F).adicCompletion ∘ b.equivFun x, ?_⟩
  refine Eq.trans ?_ (congrArg (algebraMap F' W.adicCompletion) (b.sum_equivFun x))
  rw [kw_ffgc_completionLinearCombination, Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => algebraMap_smul_algebraMap F W _ _

theorem surjective_completionLinearCombination {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F F') :
    Function.Surjective (kw_ffgc_completionLinearCombination F W b) := by
  let := kw_ffgc_rankOne_adicCompletion (W.restrict F)
  let : NontriviallyNormedField (W.restrict F).adicCompletion :=
    Valued.toNontriviallyNormedField (W.restrict F).adicCompletion ℤᵐ⁰
  let T := kw_ffgc_completionLinearCombination F W b
  intro y
  exact closure_minimal (Set.Subset.refl (Set.range T))
    T.range.isClosed_of_finiteDimensional (denseRange_completionLinearCombination F W b y)

instance kw_ffgc_finiteDimensional_adicCompletion [FiniteDimensional F F'] :
    FiniteDimensional (W.restrict F).adicCompletion W.adicCompletion := by
  exact Module.Finite.of_surjective (kw_ffgc_completionLinearCombination F W (Module.finBasis F F'))
    (surjective_completionLinearCombination F W (Module.finBasis F F'))

theorem finrank_completion_le [FiniteDimensional F F'] :
    Module.finrank (W.restrict F).adicCompletion W.adicCompletion ≤ Module.finrank F F' := by
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective
    (surjective_completionLinearCombination F W (Module.finBasis F F'))

end FiniteDimensional

section CompletionTrace

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

/-- Trace between the completed fields. -/
abbrev kw_ffgc_completionTrace [FiniteDimensional F F'] :
    W.adicCompletion →ₗ[(W.restrict F).adicCompletion] (W.restrict F).adicCompletion :=
  Algebra.trace (W.restrict F).adicCompletion W.adicCompletion

/-- Restrict the completed trace to the original extension field. -/
def completionTraceF' [FiniteDimensional F F'] : F' →ₗ[F] (W.restrict F).adicCompletion :=
  { toFun := kw_ffgc_completionTrace F W ∘ algebraMap F' W.adicCompletion
    map_add' := fun x y =>
      (congrArg (kw_ffgc_completionTrace F W) (map_add (algebraMap F' W.adicCompletion) x y)).trans
        (map_add (kw_ffgc_completionTrace F W) _ _)
    map_smul' := fun c y => by
      simp only [Function.comp_apply, RingHom.id_apply]
      rw [← algebraMap_smul_algebraMap F W, map_smul, smul_eq_mul, Algebra.smul_def] }

end CompletionTrace

section CompletionMaps

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra.IsIntegral K L]

/-- The map to a specified prolongation. -/
def completionMapOver (v : AlgebraicCurve.Place k K)
    (w : AlgebraicCurve.Place k L) (hw : w.restrict K = v) :
    v.adicCompletion →+* w.adicCompletion :=
  by
    cases hw
    exact kw_ffgc_adicCompletionComap K w

theorem continuous_completionMapOver (v : AlgebraicCurve.Place k K)
    (w : AlgebraicCurve.Place k L) (hw : w.restrict K = v) :
    Continuous (completionMapOver v w hw) := by
  cases hw
  exact continuous_adicCompletionComap K w

theorem completionMapOver_algebraMap (v : AlgebraicCurve.Place k K)
    (w : AlgebraicCurve.Place k L) (hw : w.restrict K = v) (x : K) :
    completionMapOver v w hw (algebraMap K v.adicCompletion x) =
      algebraMap L w.adicCompletion (algebraMap K L x) := by
  cases hw
  exact (adicCompletionComap_algebraMap_algebraMap K w x).symm

end CompletionMaps

private theorem completionHomExt {k K R : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing R] [TopologicalSpace R] [T2Space R] (v : Place k K)
    {f g : v.adicCompletion →+* R} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ x : K, f (algebraMap K v.adicCompletion x) = g (algebraMap K v.adicCompletion x)) :
    f = g := by
  have dense := HeightOneSpectrum.denseRange_algebraMap K v.heightOneSpectrum
  exact RingHom.ext (congrFun (dense.equalizer cf cg (funext eq)))

section CompletionMapTower

variable {k K L M : Type*} [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra k L] [Algebra k M]
    [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower k K L] [IsScalarTower k L M] [IsScalarTower k K M]
    [IsScalarTower K L M]
    [Algebra.IsIntegral K L] [Algebra.IsIntegral L M] [Algebra.IsIntegral K M]

theorem completionMapOver_trans (v : AlgebraicCurve.Place k K)
    (w : AlgebraicCurve.Place k L) (u : AlgebraicCurve.Place k M)
    (hw : w.restrict K = v) (hu : u.restrict L = w) (huv : u.restrict K = v) :
    (completionMapOver w u hu).comp (completionMapOver v w hw) =
      completionMapOver v u huv := by
  refine completionHomExt v ((continuous_completionMapOver w u hu).comp
    (continuous_completionMapOver v w hw)) (continuous_completionMapOver v u huv) ?_
  intro x
  simp only [RingHom.comp_apply, completionMapOver_algebraMap]
  exact congrArg (algebraMap M u.adicCompletion) (IsScalarTower.algebraMap_apply K L M x).symm

end CompletionMapTower

theorem completionMapOver_self
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (v : AlgebraicCurve.Place k K) (hv : v.restrict K = v) :
    completionMapOver v v hv = RingHom.id v.adicCompletion := by
  exact completionHomExt v (continuous_completionMapOver v v hv) continuous_id
    (fun x => completionMapOver_algebraMap v v hv x)

end AlgebraicCurve.Place

namespace AlgebraicCurve

section LocalResidueCompletion

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem valued_algebraMap_adicCompletion (v : Place K E) (x : E) :
    Valued.v (algebraMap E v.adicCompletion x) = v.heightOneSpectrum.valuation E x := by
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) v.heightOneSpectrum x

theorem algebraMap_mem_adicCompletionIntegers_iff (v : Place K E) (x : E) :
    algebraMap E v.adicCompletion x ∈ v.adicCompletionIntegers ↔ x ∈ v.toValuationSubring := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_adicCompletion]
  exact v.mem_iff_adicValuation_le_one.symm

theorem exists_sub_mem_adicCompletionIntegers (v : Place K E)
    (xh : v.adicCompletion) :
    ∃ x : E, algebraMap E v.adicCompletion x - xh ∈ v.adicCompletionIntegers := by
  have openBall : IsOpen {y : v.adicCompletion | y - xh ∈ v.adicCompletionIntegers} :=
    (Valued.isOpen_valuationSubring v.adicCompletion).preimage (continuous_id.sub continuous_const)
  have center : xh - xh ∈ v.adicCompletionIntegers := by rw [sub_self]; exact zero_mem _
  exact (HeightOneSpectrum.denseRange_algebraMap E v.heightOneSpectrum).exists_mem_open
    openBall ⟨xh, center⟩

end LocalResidueCompletion

end AlgebraicCurve

open AlgebraicCurve

namespace ModularCurve.KwF4gRRTate

section PoleWindowShift

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

/-- Multiplication by a power of a uniformizer moves the exponent into the natural numbers. -/
theorem clearPole (πh : u.adicCompletionIntegers) (hπh : Irreducible πh)
    (fh : u.adicCompletion) :
    ∃ M : ℕ, (πh : u.adicCompletion)^M * fh ∈ u.adicCompletionIntegers := by
  rcases eq_or_ne fh 0 with rfl | nz
  · exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  obtain ⟨n, a, form⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπh nz
  have regular : (πh : u.adicCompletion) ≠ 0 := fun h => hπh.ne_zero (Subtype.ext h)
  let m := (-n).toNat
  have pos : 0 ≤ (m : ℤ) + n := by unfold m; omega
  refine ⟨m, ?_⟩
  rw [form, Units.smul_def, Algebra.smul_def, mul_left_comm]
  change (a.val : u.adicCompletion) *
    ((πh : u.adicCompletion) ^ m * (πh : u.adicCompletion) ^ n) ∈ _
  rw [← zpow_natCast, ← zpow_add₀ regular, ← Int.toNat_of_nonneg pos, zpow_natCast]
  exact mul_mem a.val.property (pow_mem πh.property _)

theorem algebraMap_K_mem_adicCompletionIntegers (c : K) :
    algebraMap K u.adicCompletion c ∈ u.adicCompletionIntegers := by
  exact (IsScalarTower.algebraMap_apply K L u.adicCompletion c).symm ▸
    (algebraMap_mem_adicCompletionIntegers_iff u _).mpr (u.algebraMap_mem' c)

/-- Embed constants in the valuation ring of the completion. -/
def algebraMapKIntegers : K →+* u.adicCompletionIntegers :=
  (algebraMap K u.adicCompletion).codRestrict u.adicCompletionIntegers
    (algebraMap_K_mem_adicCompletionIntegers u)

instance instAlgebraKAdicCompletionIntegers : Algebra K u.adicCompletionIntegers :=
  (algebraMapKIntegers u).toAlgebra

end PoleWindowShift

end ModularCurve.KwF4gRRTate

end
