/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.FibreResidueIdentityAlong
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Trace.Trace

/-! # Descent of the residue sum along a finite separable morphism -/

public section

namespace AlgebraicCurve

open ModularCurve.KwF4R1V391a

/-- A single differential with nonzero pullback and a fibre formula
already suffices for descent, even without separability of the extension. -/
theorem residueTheorem_of_generator
    {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
    [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    [HasCanonicalDivisor (K := K) (F := E)] [HasCanonicalDivisor (K := K) (F := F)]
    [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
    [∀ v : Place K E, v.DCoordGenerates] [∀ w : Place K F, w.DCoordGenerates]
    [Nontrivial Ω[E⁄K]] [Nontrivial Ω[F⁄K]]
    (base : ResidueTheorem K E) {ω : Ω[E⁄K]} (nz : ω ≠ 0)
    (generator : kaehlerPullback K F E ω ≠ 0)
    (fibres : ∀ (v : Place K E) (a : F),
      ∑ w ∈ v.fiber F, kaehlerResidueTerm (kaehlerPullback K F E ω) (diagonalHom K F a) w =
        kaehlerResidueTerm ω (diagonalHom K E (Algebra.trace E F a)) v) :
    ResidueTheorem K F := by
  intro η hη f
  change ∑ᶠ w, kaehlerResidueTerm η (diagonalHom K F f) w = 0
  rcases isEmpty_or_nonempty (Place K F) with empty | inhabited
  · exact finsum_eq_zero_of_forall_eq_zero fun v => (empty.false v).elim
  obtain ⟨w⟩ := inhabited
  have rank : Module.finrank F Ω[F⁄K] = 1 :=
    by rw [w.parameterEquiv.symm.finrank_eq, Module.finrank_self]
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ generator).mp rank η
  simp_rw [kaehlerResidueTerm_smul_diagonal]
  have finite := kaehlerResidueTerm_support_finite_of_adeleSpace generator
    (diagonal_mem_adeleSpace (a * f))
  rw [finsum_place_eq_finsum_fiber_sum (E := E) _ finite]
  simp_rw [fibres]
  exact base nz (Algebra.trace E F (a * f))

section

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
    [Algebra E F] [IsScalarTower K E F] [Algebra.IsIntegral E F]
    [Algebra.IsSeparable E F] [IsCurveOver K E] [IsCurveOver K F]
    [∀ v : Place K E, v.DCoordGenerates] [∀ w : Place K F, w.DCoordGenerates]

/-- The fibre formula holds for every differential upstairs, including those
with zero trace. This removes any need to choose a basis differential. -/
theorem sum_kaehlerResidueTerm_eq_traceDiff
    [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
    (hf : ResidueAdjunction (fun v : Place K E => v.fiber F)
      (kaehlerPullback K F E) (Algebra.trace E F)) (v : Place K E) (η : Ω[F⁄K]) (f : F) :
    ∑ w ∈ v.fiber F, kaehlerResidueTerm η (diagonalHom K F f) w =
      kaehlerResidueTerm (traceDiff K E F (f • η)) (diagonalHom K E 1) v := by
  induction η using induction_smul_map K E F with
  | add u t hu ht =>
    rw [smul_add, map_add]
    simp only [kaehlerResidueTerm, Place.differentialCoeff_add, mul_add, map_add,
      Finset.sum_add_distrib] at hu ht ⊢
    rw [hu, ht]
  | pure a ω =>
    rw [smul_smul, traceDiff_apply, kaehlerResidueTerm_smul_diagonal _ ω 1 v, mul_one]
    simp_rw [kaehlerResidueTerm_smul_diagonal, mul_comm a f]
    exact hf v ω (f * a)

variable [PerfectField K] [Module.Finite E F]
    [HasCanonicalDivisor (K := K) (F := E)] [HasCanonicalDivisor (K := K) (F := F)]

/-- Transfer a residue theorem through a tower for which the local trace
commutes with residue on completions. -/
theorem residueTheorem_of_completion_trace (hE : ResidueTheorem K E)
    (htrace : KwF4R1V391aResidueTraceCompletionCommute K F E) :
    ResidueTheorem K F := by
  have hf := residueAdjunction_of_completion_trace htrace
    (completionTraceSum_of_isSeparable (K := K) (E := E) (F := F))
  intro η hη f
  have finite := kaehlerResidueTerm_support_finite_of_adeleSpace hη (diagonal_mem_adeleSpace f)
  change ∑ᶠ w, kaehlerResidueTerm η (diagonalHom K F f) w = 0
  rw [finsum_place_eq_finsum_fiber_sum (E := E) _ finite]
  simp_rw [sum_kaehlerResidueTerm_eq_traceDiff hf]
  by_cases h : traceDiff K E F (f • η) = 0
  · apply finsum_eq_zero_of_forall_eq_zero
    intro v
    simp only [h, kaehlerResidueTerm, Place.differentialCoeff_zero, mul_zero, map_zero]
  · exact hE h 1

end

theorem residueTheorem_of_residueTheorem_ratFunc_of_residueTraceCompletionCommute
    {K F : Type*} [Field K] [PerfectField K]
    [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [∀ w : Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    [IsCurveOver K F] [IsCurveOver K (RatFunc K)]
    [∀ u : Place K (RatFunc K), u.FiniteResidue]
    [Algebra.IsSeparable (RatFunc K) F]
    [HasCanonicalDivisor (K := K) (F := RatFunc K)]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : Place K (RatFunc K), v.DCoordGenerates]
    (hP1 : ResidueTheorem K (RatFunc K))
    (hRTCC : ModularCurve.KwF4R1V391a.KwF4R1V391aResidueTraceCompletionCommute K F (RatFunc K)) :
    ResidueTheorem K F :=
  residueTheorem_of_completion_trace hP1 hRTCC

end AlgebraicCurve
