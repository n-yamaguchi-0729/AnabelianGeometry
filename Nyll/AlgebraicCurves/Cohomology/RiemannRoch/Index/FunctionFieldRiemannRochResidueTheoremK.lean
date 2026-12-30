/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FinrankOmegaSpaceEqEllCanonicalSub
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusReachedStichtenothGenusExists
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremResidueTheoremK
public import Nyll.AlgebraicCurves.Differentials.Residues.WeilKaehlerAgreeResidueTheorem
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosed
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExists
public import Mathlib.Tactic.Linarith

/-!
Function-field Riemann–Roch from the residue theorem over algebraically closed constants.
The canonical residue comparison, attained genus and adelic index formula share their existing
implementations; no independent completion or pole-divisor construction is needed here.
-/

@[expose] public section

open AlgebraicCurve KaehlerDifferential

theorem AlgebraicCurve.riemannRoch_of_reciprocity
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    [HasCanonicalLocalResidueKStar K F] [HasSeparableResidue K F]
    (reciprocity : ∀ [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
      [∀ v : Place K F, v.DCoordGenerates] [HasPrincipalDivisors K F], ResidueTheorem K F) :
    FunctionFieldRiemannRoch K F := by
  intro hCurve hCanonical hCoordinates ω hω D
  have hC : ConstantsAreBase K F := constantsAreBase_of_isAlgClosed K F
  have hSG : StichtenothGenusExists K F :=
    RationalFunctionField.stichtenothGenusExists K F hC
  have : Nonempty (Place K F) := hSG.1
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := hSG.2.1
  have hWK : WeilKaehlerAgree K F :=
    weilKaehlerAgree_of_residueTheorem (@reciprocity hCurve hCanonical hCoordinates)
  obtain ⟨_, _, D₀, hD₀⟩ :=
    riemannGenusReached_of_stichtenothGenusExists hSG hWK hC
  have hIndex := (indexOfSpecialty_eq_of_genusReached hD₀ D).2
  rw [← finrank_omegaSpace_eq_indexOfSpecialty,
    finrank_omegaSpace_eq_ell_canonical_sub_of_genusReached hD₀ hWK hω D] at hIndex
  linarith

theorem _root_.AlgebraicCurve.functionFieldRiemannRoch_of_residueTheoremK_of_isAlgClosed
    {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F]
    [AlgebraicCurve.HasLocalResidue K F]
    [∀ w : AlgebraicCurve.Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K (RatFunc K)]
    [∀ u : AlgebraicCurve.Place K (RatFunc K), u.FiniteResidue]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K F]
    [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates]
    [FiniteDimensional (RatFunc K) F] [AlgebraicCurve.HasSeparableResidue K F]
    (hRTK : AlgebraicCurve.ResidueTheoremK K F) :
    AlgebraicCurve.FunctionFieldRiemannRoch K F := by
  apply riemannRoch_of_reciprocity
  intro _ _ _
  exact residueTheorem_of_residueTheoremK hRTK
