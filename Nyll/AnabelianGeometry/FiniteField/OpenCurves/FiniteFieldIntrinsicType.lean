/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.CompactificationH1FromOpenCurve
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.GaloisCohomology.FieldTheory.PerfectFinitelyGenerated

/-!
# The actual intrinsic proper rank over the positive-characteristic base

The existing Frobenius scalar-power-core theorem identifies the actual proper H1 image
without a section or a weight hypothesis. Injectivity of the actual open-immersion pullback
and the proved proper H1 basis give its exact rank. Together with
`finite_of_perfect_fg_charP`, this covers the finite-field arithmetic case of the perfect
finitely generated base. All geometric comparison data below are those of the original
compactification; no invariance of the proper part is an input.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry.FiniteField

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

local instance intrinsicType_modelGeometricallyIntegral
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) : GeometricallyIntegral M.toBase :=
  geometricallyIntegral_of_isAlgClosed M.toBase

/-- The intrinsic scalar-power core of the original inverse Frobenius has
rank twice the genus of the actual compactification, with no section input. -/
theorem scalarPowerCore_finrank_eq_twice_geometricGenus
    {k K F : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C)
    [IsIntegral (pullback (specMap k K) (i ≫ c))]
    [CompactSpace (pullback (specMap k K) (i ≫ c) : Scheme)]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) (i ≫ c) ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    {Ω : Type} [Field Ω] [Algebra (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) (i ≫ c)).functionField Ω]
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : K)) :
    let θU := coefficientBaseChangeIso k K (i ≫ c)
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    Module.finrank ℚ_[p]
      (LinearMap.scalarPowerCore (rationalEllAdicPullback θU.inv (p : ℕ) 1)
        (Fintype.card k : ℚ_[p])) = 2 * geometricGenus K M.toBase := by
  intro θU
  have hcore := properH1_range_eq_scalarPowerCore c i M eC heC j hj hproj hbase
    (Ω := Ω) p hp
  rw [← hcore]
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase z).2)
  let x := (pullback (specMap k K) (i ≫ c)).genericExtensionMorphism Ω
  have hinj : Function.Injective (rationalEllAdicPullback j (p : ℕ) 1) :=
    rationalEllAdicH1Pullback_injective j x (p : ℕ)
      (fundamentalGroupHom_surjective_of_isOpenImmersion j x)
  rw [LinearMap.finrank_range_of_inj hinj]
  obtain ⟨b⟩ := nonempty_basis_properRationalEllAdicH1 M p hp
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end AnabelianGeometry.FiniteField
