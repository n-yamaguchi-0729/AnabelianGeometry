/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.FibreIdentity
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTraceCompletionCommute
public import Nyll.AlgebraicCurves.FunctionFields.NormTrace.CompletionTraceSumSeparable
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction

/-! # Residue transfer from the completed trace -/

public section

namespace AlgebraicCurve

open ModularCurve.KwF4R1V391a

section

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
    [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
    [HasPrincipalDivisors K F]

/-- Regroup a finitely supported family by restriction of places. -/
theorem finsum_place_eq_finsum_fiber_sum
    {M : Type*} [AddCommMonoid M] (g : Place K F → M) (hg : (Function.support g).Finite) :
    ∑ᶠ w, g w = ∑ᶠ v : Place K E, ∑ w ∈ v.fiber F, g w := by
  classical
  rw [finsum_eq_finsetSum_of_support_subset g (s := hg.toFinset)
    (fun _ hw => hg.mem_toFinset.mpr hw),
    ← finsum_sum_filter (fun w : Place K F => w.restrict E) hg.toFinset g]
  refine finsum_congr fun v => Finset.sum_subset ?_ ?_
  · exact fun _ h => Place.mem_fiber.mpr (Finset.mem_filter.mp h).2
  · intro w hw out
    by_contra nz
    exact out (Finset.mem_filter.mpr ⟨hg.mem_toFinset.mpr nz, Place.mem_fiber.mp hw⟩)

variable [HasCanonicalLocalResidueKStar K E]

/-- If a completed sum comes from the field, its residue can be computed
by summing the residues of any integral-error approximations. -/
private theorem residue_of_completed_sum (v : Place K E) {ι : Type*}
    (s : Finset ι) (x : ι → v.adicCompletion) (a : E)
    (total : algebraMap E v.adicCompletion a = ∑ i ∈ s, x i) :
    ∑ i ∈ s, kwHgfV352_localResidueCompletion v (x i) = v.localResidue a := by
  change ∑ i ∈ s, v.completedResidue (x i) = _
  rw [← map_sum, ← total]
  exact completionResidue_algebraMap v a

variable [HasPrincipalDivisors K E] [HasCanonicalLocalResidueKStar K F]
    [∀ w : Place K F, w.FiniteResidue] [FiniteDimensional E F]
    [Nontrivial Ω[E⁄K]] [∀ v : Place K E, v.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] [∀ w : Place K F, w.DCoordGenerates]

/-- Absorb the downstairs differential coefficient into the function
*before* applying the sum of completed traces. This works for every form. -/
theorem residueAdjunction_of_completion_trace
    (commute : KwF4R1V391aResidueTraceCompletionCommute K F E)
    (trace : KwHgfV352CompletionTraceSum K F E) :
    ResidueAdjunction (fun v : Place K E => v.fiber F)
      (kaehlerPullback K F E) (Algebra.trace E F) := by
  intro v ω f
  let c := v.differentialCoeff ω
  let g := algebraMap E F c * f
  have pull : kaehlerPullback K F E ω =
      algebraMap E F c • kaehlerPullback K F E v.dCoord := by
    change KaehlerDifferential.map K K E F ω =
      algebraMap E F c • KaehlerDifferential.map K K E F v.dCoord
    rw [algebraMap_smul, ← LinearMap.map_smul,
      show c • v.dCoord = ω from v.differentialCoeff_smul_dCoord ω]
  have down : Algebra.trace E F g = Algebra.trace E F f * c := by
    unfold g
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  let z := fun w : ↥(v.fiber F) => kwHgfV352_completionTraceAt v w.val w.property g
  have aggregate := residue_of_completed_sum v (v.fiber F).attach z (Algebra.trace E F g)
    (trace v g)
  rw [down] at aggregate
  rw [← Finset.sum_attach (v.fiber F) (fun w =>
    kaehlerResidueTerm (kaehlerPullback K F E ω) (diagonalHom K F f) w)]
  trans ∑ w ∈ (v.fiber F).attach, Algebra.trace K v.ResidueField
      (kwHgfV352_localResidueCompletion v (z w))
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [pull, kaehlerResidueTerm_smul_diagonal]
    exact commute v w.val w.property g
  · rw [← map_sum, aggregate, kaehlerResidueTerm, diagonalHom_apply]

end

theorem fibreResidueIdentityAlong_of_separableAlong_of_dCoordGenerates
    {K F F' : Type*} [Field K] [PerfectField K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [IsCurveOver K F] [IsCurveOver K F']
    [∀ v : Place K F, v.DCoordGenerates] [∀ w : Place K F', w.DCoordGenerates]
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ)
    (hsep : SeparableAlong K φ) : FibreResidueIdentityAlong φ hφ := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have : Module.Finite F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  have tower := residueAdjunction_of_completion_trace
    (residueTraceCompletionCommute (K := K) (E := F) (F := F'))
    (completionTraceSum_of_isSeparable (K := K) (E := F) (F := F'))
  exact fun v ω f => tower v ω f

end AlgebraicCurve
