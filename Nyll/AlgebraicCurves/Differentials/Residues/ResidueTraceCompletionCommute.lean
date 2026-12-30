/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.TateAgreement
public import Nyll.AlgebraicCurves.Differentials.Residues.TateChainRule
public import Nyll.AlgebraicCurves.Differentials.Residues.TateCommFinite
public import Nyll.AlgebraicCurves.Differentials.Residues.TateTraceCompatSeparable

/-! # Local residues of a differential and its completed trace

The comparison with Tate residues is valid for every differential
at the upstairs point. The chain rule specializes it to a pulled-back
coordinate, after which compatibility with the trace identifies the
downstairs value.
-/

@[expose] public section

open AlgebraicCurve KaehlerDifferential ModularCurve.KwF4R1V391a

namespace ModularCurve.KwF4gRRTate

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem tateRes_of_form [HasCanonicalLocalResidueKStar K F]
    (hfin : KwF4gRRTateCommFinite K F) (agreement : KwF4gRRTateAgreement K F hfin)
    (w : Place K F) [w.FiniteResidue] (ω : Ω[F⁄K]) (x : F) :
    @tateRes K F _ _ _ w
        (algebraMap F w.adicCompletion x * algebraMap F w.adicCompletion (w.differentialCoeff ω))
        (algebraMap F w.adicCompletion w.uniformizer) (hfin w _ _) =
      kaehlerResidueTerm ω (diagonalHom K F x) w := by
  have h := agreement w (algebraMap F w.adicCompletion (x * w.differentialCoeff ω))
  rw [completionResidue_algebraMap, map_mul] at h
  exact h

variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]

theorem residueTraceCompletionCommute_of_tate
    [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
    [Nontrivial Ω[F⁄K]] [∀ w : Place K F, w.DCoordGenerates]
    [∀ u : Place K E, u.FiniteResidue]
    (hfinF : KwF4gRRTateCommFinite K F) (hfinE : KwF4gRRTateCommFinite K E)
    (hAF : KwF4gRRTateAgreement K F hfinF) (hAE : KwF4gRRTateAgreement K E hfinE)
    (hC : KwF4gRRTateChainRule K F E hfinF)
    (hT : KwF4gRRTateTraceCompat K F E hfinF hfinE) :
    KwF4R1V391aResidueTraceCompletionCommute K F E := by
  intro _ _ _ v _ w _ hw g
  have upstairs := (hC v w hw (algebraMap F w.adicCompletion g)).trans
    (tateRes_of_form hfinF hAF w (kaehlerPullback K F E v.dCoord) g)
  have downstairs := (hT v w hw g).trans (hAE v (kwHgfV352_completionTraceAt v w hw g))
  exact upstairs.symm.trans downstairs

end ModularCurve.KwF4gRRTate

namespace AlgebraicCurve

open ModularCurve.KwF4gRRTate in
theorem residueTraceCompletionCommute
    {K F E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F]
    [∀ u : AlgebraicCurve.Place K E, u.FiniteResidue]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K E] [PerfectField K]
    [Nontrivial Ω[F⁄K]] [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra.IsSeparable E F] :
    ModularCurve.KwF4R1V391a.KwF4R1V391aResidueTraceCompletionCommute K F E :=
  residueTraceCompletionCommute_of_tate tateCommFinite tateCommFinite
    (tateAgreement tateCommFinite) (tateAgreement tateCommFinite)
    (tateChainRule tateCommFinite) (tateTraceCompat_of_isSeparable tateCommFinite tateCommFinite)

end AlgebraicCurve
