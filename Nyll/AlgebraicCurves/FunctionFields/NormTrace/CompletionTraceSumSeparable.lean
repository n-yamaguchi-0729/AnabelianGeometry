/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Nyll.AlgebraicCurves.Differentials.Residues.TateTrace
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.ValuedFieldTheory.Valuation.Completion.TensorProductProductFormulas
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Completion
public import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion


import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.Approximation
import StacksFrontier.RingTheory.DiscreteValuationRing.FundamentalIdentity
import StacksFrontier.RingTheory.Norm.BaseChangeProduct

/-!
# Tensor decomposition at a finite fibre

Weak approximation makes the image of the diagonal tensor map dense. It is
also a finite dimensional subspace, so the map is onto. The local fundamental
identity and the global degree sum give equality of dimensions.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs.CompletionTraceSum_of_isSeparable

noncomputable section


open AlgebraicCurve AlgebraicCurve.Place IsDedekindDomain TensorProduct IsLocalRing
open scoped AlgebraicCurve.Place Valued WithZero

section Filtration

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem filtration (v : Place K F) (n : ℕ) (x : v.adicCompletionIntegers) :
    x ∈ maximalIdeal v.adicCompletionIntegers ^ n ↔
      Valued.v (x : v.adicCompletion) ≤ WithZero.exp (-(n : ℤ)) := by
  change x ∈ v.heightOneSpectrum.completionIdeal F ^ n ↔ _
  rw [HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow, WithZero.exp_eq_coe_ofAdd]

private theorem orderOnePower (n : ℕ) :
    (WithZero.exp (-1 : ℤ)) ^ n = WithZero.exp (-(n : ℤ)) := by
  rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]

end Filtration

section IntegerComap

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (F)
variable [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

private theorem maps_into_ramification_power :
    (maximalIdeal (W.restrict F).adicCompletionIntegers).map
        (kw_ffgc_adicCompletionComapIntegers F W) ≤
      maximalIdeal W.adicCompletionIntegers ^ W.ramificationIndex F := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have bound := (filtration (W.restrict F) 1 x).mp (by rwa [pow_one])
  rw [Nat.cast_one] at bound
  rw [Ideal.mem_comap, filtration, adicCompletionComapIntegers_coe,
    valued_adicCompletionComap, ← orderOnePower]
  exact pow_le_pow_left₀ zero_le bound _

/-- Pulling back a unit along the map of completed valuation rings gives a unit. -/
theorem _root_.AlgebraicCurve.adicCompletionComapIntegers_isLocalHom :
    IsLocalHom (kw_ffgc_adicCompletionComapIntegers F W) :=
  ⟨fun x hx => not_not.mp fun h =>
    (notMem_maximalIdeal.mpr hx)
      ((Ideal.pow_le_self (W.ramificationIndex_pos (F := F)).ne')
        (maps_into_ramification_power F W (Ideal.mem_map_of_mem _
          ((IsLocalRing.mem_maximalIdeal x).mpr h))))⟩

end IntegerComap

section FiberAlgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

/-- Transport the canonical algebra on the completion to a specified base place. -/
scoped instance kwF4R1V384a_instAlgebraFiberCompletion (v : Place K E) (w' : v.fiber F) :
    Algebra v.adicCompletion w'.val.adicCompletion := by
  obtain ⟨w, hw⟩ := w'
  obtain rfl := (Place.mem_fiber.mp hw : w.restrict E = v)
  exact kw_ffgc_algebraAdicCompletionComap E w

/-- Both scalar maps agree on elements of the uncompleted field. -/
scoped instance kwF4R1V384a_instIsScalarTowerFiberCompletion (v : Place K E) (w' :
  v.fiber F) :
    IsScalarTower E v.adicCompletion w'.val.adicCompletion := by
  obtain ⟨w, hw⟩ := w'
  obtain rfl := (Place.mem_fiber.mp hw : w.restrict E = v)
  exact IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply E F w.adicCompletion t).trans
      (adicCompletionComap_algebraMap_algebraMap E w t)

/-- Each factor has finite rank over the base completion. -/
scoped instance kwF4R1V384a_instFiniteDimensionalFiberCompletion [FiniteDimensional E F]
    (v : Place K E) (w' : v.fiber F) :
    FiniteDimensional v.adicCompletion w'.val.adicCompletion := by
  obtain ⟨w, hw⟩ := w'
  obtain rfl := (Place.mem_fiber.mp hw : w.restrict E = v)
  exact kw_ffgc_finiteDimensional_adicCompletion E w

omit [HasPrincipalDivisors K E] in
private theorem continuousScalars (v : Place K E) (w : v.fiber F) :
    ContinuousSMul v.adicCompletion w.val.adicCompletion := by
  obtain ⟨w, hw⟩ := w
  obtain rfl := (Place.mem_fiber.mp hw : w.restrict E = v)
  exact kw_ffgc_continuousSMul_adicCompletionComap E w

end FiberAlgebra

section BaseChange

variable {K : Type*} (F : Type*) [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F] [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]

/-- Extend the embedding of functions by scalars to the completed base. -/
def completionTensorComponent (v : Place K E) (w' : v.fiber F) :
    v.adicCompletion ⊗[E] F →ₐ[v.adicCompletion] w'.val.adicCompletion :=
  Algebra.TensorProduct.liftEquivRight E v.adicCompletion F w'.val.adicCompletion
    (IsScalarTower.toAlgHom E F w'.val.adicCompletion)

/-- The simultaneous extension of all the embeddings over one place. -/
def completionTensorDiagonal (v : Place K E) :
    v.adicCompletion ⊗[E] F →ₐ[v.adicCompletion]
      ((w' : v.fiber F) → w'.val.adicCompletion) :=
  AlgHom.pi (completionTensorComponent F v)

variable {F}

omit [HasPrincipalDivisors K E] in
private theorem onFunctions (v : Place K E) (g : F) (w : v.fiber F) :
    completionTensorDiagonal F v ((1 : v.adicCompletion) ⊗ₜ[E] g) w =
      algebraMap F w.val.adicCompletion g :=
  AlgHom.congr_fun ((Algebra.TensorProduct.liftEquivRight E v.adicCompletion F
    w.val.adicCompletion).symm_apply_apply (IsScalarTower.toAlgHom E F w.val.adicCompletion)) g

omit [HasPrincipalDivisors K E] in
private theorem diagonalSurjective [FiniteDimensional E F] (v : Place K E) :
    Function.Surjective (completionTensorDiagonal F v) := by
  let := kw_ffgc_rankOne_adicCompletion v
  let : NontriviallyNormedField v.adicCompletion :=
    Valued.toNontriviallyNormedField v.adicCompletion ℤᵐ⁰
  have : ∀ w : v.fiber F, ContinuousSMul v.adicCompletion w.val.adicCompletion :=
    continuousScalars v
  let d := (completionTensorDiagonal F v).toLinearMap
  have h := FunctionField.denseRange_pi_placeCompletion
    (fun w : v.fiber F => w.val) Subtype.val_injective
  intro y
  refine closure_minimal ?_ d.range.isClosed_of_finiteDimensional (h y)
  rintro _ ⟨g, rfl⟩
  exact ⟨(1 : v.adicCompletion) ⊗ₜ[E] g, funext (onFunctions v g)⟩

end BaseChange

section LocalDegree

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

/-- The separable closure in a completed factor is closed and contains the
dense image of the original extension. -/
theorem _root_.AlgebraicCurve.Place.isSeparable_fiberCompletion
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    (v : Place K E) (w' : v.fiber F) :
    Algebra.IsSeparable v.adicCompletion w'.val.adicCompletion := by
  let := kw_ffgc_rankOne_adicCompletion v
  let : NontriviallyNormedField v.adicCompletion :=
    Valued.toNontriviallyNormedField v.adicCompletion ℤᵐ⁰
  have : ContinuousSMul v.adicCompletion w'.val.adicCompletion := continuousScalars v w'
  let S := separableClosure v.adicCompletion w'.val.adicCompletion
  have closed : IsClosed (S : Set w'.val.adicCompletion) :=
    S.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  refine ⟨fun x => mem_separableClosure_iff.mp ?_⟩
  refine closure_minimal ?_ closed
    (HeightOneSpectrum.denseRange_algebraMap F w'.val.heightOneSpectrum x)
  rintro _ ⟨t, rfl⟩
  exact mem_separableClosure_iff.mpr (IsSeparable.tower_top v.adicCompletion
    (IsSeparable.map (IsScalarTower.toAlgHom E F w'.val.adicCompletion)
      (algebraMap F w'.val.adicCompletion).injective (Algebra.IsSeparable.isSeparable E t)))

private theorem completionIndex (w : Place K F) :
    Stacks.DiscreteValuationRing.Ramification.ramificationIdx
      (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers = w.ramificationIndex E := by
  have : FaithfulSMul (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (adicCompletionComapIntegers_injective E w)
  have hpow :=
    Stacks.DiscreteValuationRing.Ramification.map_maximalIdeal_eq_maximalIdeal_pow_ramificationIdx
      (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers
  have hmax := maximalIdeal.isMaximal w.adicCompletionIntegers
  have strict := Ideal.pow_right_strictAnti _ (Ring.ne_bot_of_isMaximal_of_not_isField hmax
    (IsDiscreteValuationRing.not_isField _)) hmax.ne_top
  refine le_antisymm (le_of_not_gt fun h => ?_) (strict.le_iff_ge.mp ?_)
  · have le := hpow.le.trans (Ideal.pow_le_pow_right h)
    obtain ⟨t, ht⟩ := HeightOneSpectrum.adicCompletion.exists_uniformizer E
      (w.restrict E).heightOneSpectrum
    have val : Valued.v (t : (w.restrict E).adicCompletion) = WithZero.exp (-1 : ℤ) := ht
    have mem : t ∈ maximalIdeal (w.restrict E).adicCompletionIntegers := by
      simpa only [pow_one] using
        ((filtration (w.restrict E) 1 t).mpr (by rw [val, Nat.cast_one]))
    have upper := (filtration w (w.ramificationIndex E + 1)
      (kw_ffgc_adicCompletionComapIntegers E w t)).mp (le (Ideal.mem_map_of_mem _ mem))
    rw [adicCompletionComapIntegers_coe, valued_adicCompletionComap, val,
      orderOnePower, WithZero.exp_le_exp, Nat.cast_add, Nat.cast_one] at upper
    omega
  · exact hpow.ge.trans (maps_into_ramification_power E w)

private theorem residueDegree (w : Place K F) :
    (maximalIdeal w.adicCompletionIntegers).inertiaDeg (w.restrict E).adicCompletionIntegers =
      w.inertiaDeg E := by
  have : IsLocalHom (algebraMap (w.restrict E).adicCompletionIntegers
      w.adicCompletionIntegers) := adicCompletionComapIntegers_isLocalHom E w
  rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal (w.restrict E).adicCompletionIntegers)
    (maximalIdeal w.adicCompletionIntegers)]
  let residueAlgebra : Algebra (w.restrict E).ResidueField w.ResidueField :=
    (restrictResidueMap E w).toAlgebra
  refine (@Algebra.finrank_eq_of_equiv_equiv _ _ _ _ residueAlgebra _ _ _ _ _
    (HeightOneSpectrum.ResidueFieldEquivCompletionResidueField E (w.restrict E).heightOneSpectrum)
    (HeightOneSpectrum.ResidueFieldEquivCompletionResidueField F w.heightOneSpectrum) ?_).symm
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  have square : kw_ffgc_adicCompletionComapIntegers E w
      (algebraMap (w.restrict E).toValuationSubring (w.restrict E).adicCompletionIntegers a) =
      algebraMap w.toValuationSubring w.adicCompletionIntegers (restrictInclusion E w a) :=
    Subtype.ext (adicCompletionComap_algebraMap_algebraMap E w (a : E)).symm
  exact congrArg (IsLocalRing.residue w.adicCompletionIntegers) square

/-- Apply the local fundamental identity whenever the integral extension is finite. -/
theorem _root_.AlgebraicCurve.Place.finrank_adicCompletion_restrict_of_finite_integers
    [FiniteDimensional E F] (w' : Place K F)
    [Module.Finite (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers] :
    (Module.finrank (w'.restrict E).adicCompletion w'.adicCompletion : ℤ) =
      (w'.ramificationIndex E : ℤ) * (w'.inertiaDeg E : ℤ) := by
  have : IsLocalHom (algebraMap (w'.restrict E).adicCompletionIntegers
      w'.adicCompletionIntegers) := adicCompletionComapIntegers_isLocalHom E w'
  have : FaithfulSMul (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (adicCompletionComapIntegers_injective E w')
  have : Module.Flat (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have degree := Stacks.DiscreteValuationRing.Ramification.ramificationIdx_mul_inertiaDeg_eq_finrank
    (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers
    (w'.restrict E).adicCompletion w'.adicCompletion
  rw [completionIndex, residueDegree] at degree
  exact_mod_cast degree.symm

/-- In a separable extension the integral closure of the complete DVR is finite. -/
theorem _root_.AlgebraicCurve.Place.moduleFinite_adicCompletionIntegers_of_isSeparable
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] (w' : Place K F) :
    Module.Finite (w'.restrict E).adicCompletionIntegers w'.adicCompletionIntegers := by
  have : Algebra.IsSeparable (w'.restrict E).adicCompletion w'.adicCompletion :=
    Place.isSeparable_fiberCompletion (w'.restrict E) ⟨w', restrict_mem_fiber w'⟩
  have : Algebra.IsAlgebraic (w'.restrict E).adicCompletion w'.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  have : IsIntegralClosure w'.adicCompletionIntegers
      (w'.restrict E).adicCompletionIntegers w'.adicCompletion :=
    isIntegralClosure_adicCompletionIntegers E w'
  have := IsIntegralClosure.isNoetherian (w'.restrict E).adicCompletionIntegers
    (w'.restrict E).adicCompletion w'.adicCompletion w'.adicCompletionIntegers
  exact Module.IsNoetherian.finite _ _

end LocalDegree

end

open AlgebraicCurve
open scoped AlgebraicCurve.Place TensorProduct

/-- Local degree of a separable extension in terms of the original places. -/
theorem _root_.AlgebraicCurve.Place.finrank_adicCompletion_restrict
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (w : AlgebraicCurve.Place k L) :
    (Module.finrank (w.restrict K).adicCompletion w.adicCompletion : ℤ) =
      (w.ramificationIndex K : ℤ) * (w.inertiaDeg K : ℤ) :=
  by
    have := Place.moduleFinite_adicCompletionIntegers_of_isSeparable (E := K) w
    exact Place.finrank_adicCompletion_restrict_of_finite_integers w

private theorem fibreRank
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) :
    Module.finrank v.adicCompletion ((w : v.fiber L) → w.val.adicCompletion) =
      Module.finrank K L := by
  have free (w : v.fiber L) : Module.Free v.adicCompletion w.val.adicCompletion :=
    Module.Free.of_divisionRing _ _
  have rank : Module.finrank v.adicCompletion ((w : v.fiber L) → w.val.adicCompletion) =
      ∑ w : v.fiber L, Module.finrank v.adicCompletion w.val.adicCompletion :=
    Module.finrank_pi_fintype v.adicCompletion
  rw [rank, ← Nat.cast_inj (R := ℤ), Nat.cast_sum]
  refine Eq.trans ?_ (Place.sum_ramificationIndex_mul_inertiaDeg (F' := L) v)
  rw [← Finset.sum_attach (v.fiber L)
    (fun w => (w.ramificationIndex K : ℤ) * (w.inertiaDeg K : ℤ))]
  refine Finset.sum_congr rfl ?_
  rintro ⟨w, hw⟩ _
  obtain rfl := (Place.mem_fiber.mp hw : w.restrict K = v)
  exact Place.finrank_adicCompletion_restrict w

/-- Weak approximation gives surjectivity and equality of ranks gives injectivity. -/
theorem completionTensorDiagonal_bijective
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) :
    Function.Bijective (completionTensorDiagonal L v) :=
  by
    have dim : Module.finrank v.adicCompletion (v.adicCompletion ⊗[K] L) =
        Module.finrank v.adicCompletion ((w : v.fiber L) → w.val.adicCompletion) :=
      by rw [Module.finrank_baseChange, fibreRank]
    have onto := diagonalSurjective (F := L) v
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := (completionTensorDiagonal L v).toLinearMap)).mpr onto, onto⟩

/-- Splitting over the completion indexed by the entire fibre. -/
noncomputable def _root_.AlgebraicCurve.completionTensorEquiv
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) :
    v.adicCompletion ⊗[K] L ≃ₐ[v.adicCompletion]
      ((w : v.fiber L) → w.val.adicCompletion) :=
  AlgEquiv.ofBijective _ (completionTensorDiagonal_bijective v)

/-- The image of a diagonal function at any place in the fibre. -/
theorem _root_.AlgebraicCurve.completionTensorEquiv_one_tmul
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) (x : L) (w : v.fiber L) :
    AlgebraicCurve.completionTensorEquiv (L := L) v ((1 : v.adicCompletion) ⊗ₜ[K] x) w =
      algebraMap L w.val.adicCompletion x := by
  exact onFunctions v x w

/-- Evaluation on pure tensors follows by linearity over the completed base. -/
theorem _root_.AlgebraicCurve.completionTensorEquiv_tmul
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) (c : v.adicCompletion) (x : L) (w : v.fiber L) :
    AlgebraicCurve.completionTensorEquiv (L := L) v (c ⊗ₜ[K] x) w =
      algebraMap v.adicCompletion w.val.adicCompletion c *
        algebraMap L w.val.adicCompletion x :=
  by
    rw [show c ⊗ₜ[K] x = c • ((1 : v.adicCompletion) ⊗ₜ[K] x) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, Pi.smul_apply, AlgebraicCurve.completionTensorEquiv_one_tmul, Algebra.smul_def]

/-- Compute the trace after extending scalars and taking the trace of each block. -/
theorem _root_.AlgebraicCurve.completionTraceSum_of_isSeparable
    {K F E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsSeparable E F] :
    AlgebraicCurve.KwHgfV352CompletionTraceSum K F E :=
  by
    intro _ _ _ v g
    rw [ValuationTheory.Completion.baseChange_pi_trace_eq_sum
      (fun w : v.fiber F => w.val.adicCompletion)
      (AlgebraicCurve.completionTensorEquiv (L := F) v) g]
    refine Finset.sum_congr rfl ?_
    rintro ⟨w, hw⟩ _
    rw [AlgebraicCurve.completionTensorEquiv_one_tmul]
    obtain rfl := (Place.mem_fiber.mp hw : w.restrict E = v)
    rfl

/-- Extend the norm to the completion and factor it over the product algebra. -/
theorem _root_.AlgebraicCurve.completionNormProduct_of_isSeparable
    {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [AlgebraicCurve.HasPrincipalDivisors k K] [AlgebraicCurve.HasPrincipalDivisors k L]
    (v : AlgebraicCurve.Place k K) (x : L) :
    algebraMap K v.adicCompletion (Algebra.norm K x) =
      ∏ w : v.fiber L,
        cast (congrArg (fun u : AlgebraicCurve.Place k K => u.adicCompletion)
          (AlgebraicCurve.Place.mem_fiber.mp w.property))
          (Algebra.norm (w.val.restrict K).adicCompletion
            (algebraMap L w.val.adicCompletion x)) := by
  have free (w : v.fiber L) : Module.Free v.adicCompletion w.val.adicCompletion :=
    Module.Free.of_divisionRing _ _
  rw [← Stacks.Norm.norm_tmul_one (A := v.adicCompletion) x,
    ← Algebra.norm_eq_of_algEquiv (AlgebraicCurve.completionTensorEquiv (L := L) v)
      (1 ⊗ₜ[K] x), Stacks.Norm.norm_pi_apply]
  refine Finset.prod_congr rfl ?_
  rintro ⟨w, hw⟩ _
  rw [AlgebraicCurve.completionTensorEquiv_one_tmul]
  obtain rfl := (Place.mem_fiber.mp hw : w.restrict K = v)
  rfl

end AlgebraicCurves.FunctionFields.Proofs.CompletionTraceSum_of_isSeparable
end ProofImplementation
