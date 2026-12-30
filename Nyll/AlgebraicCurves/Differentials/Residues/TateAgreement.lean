/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.TateCompression
public import Nyll.AlgebraicCurves.Differentials.Residues.CohenPrincipalParts

/-! # Agreement of the Tate trace with the trace of the local residue

Take principal parts to be the vectors killed by a power of the
corrected shift. The crossing term of the shift is the constant
embedding composed with residue. Cycling these two factors computes
the Tate trace on the residue field.
-/

@[expose] public section

open AlgebraicCurve AlgebraicCurve.Place AlgebraicCurve.Place.CompletionQuotients
open AlgebraicCurve.Place.Cohen ModularCurve.KwF4gRRTate

theorem AlgebraicCurve.tateAgreement
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [AlgebraicCurve.IsCurveOver K L] [PerfectField K]
    [∀ u : AlgebraicCurve.Place K L, u.FiniteResidue]
    (hfin : ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K L) :
    ModularCurve.KwF4gRRTate.KwF4gRRTateAgreement K L hfin := by
  intro u _ x
  have : FiniteDimensional K u.ResidueField := Place.FiniteResidue.finite
  have : Algebra.IsSeparable K u.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨S⟩ := completionSection_nonempty_generic u
  have h := Cohen.complement u S
  let p := (adicIntegersKSubmod u).projection (principalParts u S) h
  have same : SameRangeIdemProjectors (tateProj u) p :=
    ⟨fun a => LinearMap.congr_fun (tateProj_idem u) a,
      fun a => Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h a),
      (range_tateProj u).trans (Submodule.range_projection h).symm⟩
  let π := algebraMap L u.adicCompletion u.uniformizer
  have hpFinite := hfin u x π
  have hqFinite := commFiniteGen u p same x π
  unfold tateRes
  refine (projectorIndep u p same x π (pi_integral u)).trans ?_
  refine (compressed_shift_trace _ _ h (lmulK u x) (lmulK u π)
    u.completedResidue (constants u S).toLinearMap
    (fun a => mul_left_comm x π a)
    (fun a ha => by
      change a ∈ u.adicCompletionIntegers at ha
      have mem := mul_mem (pi_integral u) ha
      exact mem)
    (fun _ ha => localResidueCompletion_eq_zero_of_mem_integers u ha)
    (constant_integral u S) (step_closed u S)).trans ?_
  exact congrArg (LinearMap.trace K u.ResidueField)
    (show u.completedResidue ∘ₗ lmulK u x ∘ₗ (constants u S).toLinearMap =
      Algebra.lmul K u.ResidueField (kwHgfV352_localResidueCompletion u x) from
        LinearMap.ext (residue_mul_constant u S x))
