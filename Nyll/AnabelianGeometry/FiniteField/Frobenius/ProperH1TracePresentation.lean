/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.CompactificationH1FromOpenCurve
public import Nyll.EtaleFundamentalGroups.Cohomology.FrobeniusKernelCharacters
public import Nyll.EtaleCohomology.Classical.AdicIsomorphism
public import Nyll.EtaleCohomology.Frobenius.RationalAdic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientActionComparison
public import Nyll.EtaleCohomology.Frobenius.ScalarPowerRanges

/-!
# The proper image detected by the original geometric Frobenius

The actual pullback symmetry carries inverse coefficient pullback to the
geometric Frobenius operator used by the trace formula. Consequently the
original compactification image, in that same cohomology carrier, is its
intrinsic scalar-power core. The open curve retains its specified structural
map through the proved compactification square.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology
  finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic)

namespace AnabelianGeometry.FiniteField

/-- Pullback along an inverse isomorphism intertwines the endomorphisms from
a commuting square. -/
theorem rationalEllAdicPullback_iso_intertwines
    {X Y : Scheme.{uGeom}} (s : X ≅ Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (h : a ≫ s.hom = s.hom ≫ b) (ℓ : ℕ) [Fact ℓ.Prime]
    (G : Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y 1))
    (hG : G = rationalEllAdicCohomologyPullback ℓ b 1) :
    let E := rationalEllAdicCohomologyIso ℓ s.symm 1
    ∀ v, E (rationalEllAdicCohomologyPullback ℓ a 1 v) = G (E v) := by
  intro E v
  have hinv : b ≫ s.inv = s.inv ≫ a := by
    apply (cancel_mono s.hom).1
    calc
      (b ≫ s.inv) ≫ s.hom = b := by
        rw [Category.assoc, s.inv_hom_id, Category.comp_id]
      _ = (s.inv ≫ a) ≫ s.hom := by
        rw [Category.assoc, h, ← Category.assoc, s.inv_hom_id, Category.id_comp]
  have hleft := rationalEllAdicCohomologyPullback_comp s.inv a ℓ 1
  have hright := rationalEllAdicCohomologyPullback_comp b s.inv ℓ 1
  have hmaps := congrArg (fun g : Y ⟶ X => rationalEllAdicCohomologyPullback ℓ g 1) hinv.symm
  have hcomp := hleft.symm.trans (hmaps.trans hright)
  exact (LinearMap.congr_fun hcomp v).trans (LinearMap.congr_fun hG (E v)).symm

private theorem range_eq_scalarPowerCore_of_equivariant
    {𝕜 V W Z : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [AddCommGroup Z] [Module 𝕜 Z]
    (E : V ≃ₗ[𝕜] W) (T : Module.End 𝕜 V) (G : Module.End 𝕜 W)
    (A : Z →ₗ[𝕜] V) (B : Z →ₗ[𝕜] W) (q : 𝕜)
    (hE : ∀ v, E (T v) = G (E v)) (hB : B = E.toLinearMap.comp A)
    (hA : LinearMap.range A = LinearMap.scalarPowerCore T q) :
    LinearMap.range B = LinearMap.scalarPowerCore G q := by
  rw [hB, LinearMap.range_comp, hA]
  exact LinearMap.scalarPowerCore_map_eq T G E hE q

private theorem pullbackIso_range_eq_scalarPowerCore
    {X Y Z : Scheme.{uGeom}} (s : X ≅ Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (h : a ≫ s.hom = s.hom ≫ b) (ℓ : ℕ) [Fact ℓ.Prime]
    (j : X ⟶ Z) (G : Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y 1))
    (hG : G = rationalEllAdicCohomologyPullback ℓ b 1) (q : ℚ_[ℓ])
    (hcore : LinearMap.range (rationalEllAdicCohomologyPullback ℓ j 1) =
      LinearMap.scalarPowerCore (rationalEllAdicCohomologyPullback ℓ a 1) q) :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ (s.inv ≫ j) 1) =
      LinearMap.scalarPowerCore G q := by
  let E := rationalEllAdicCohomologyIso ℓ s.symm 1
  exact range_eq_scalarPowerCore_of_equivariant E
    (rationalEllAdicCohomologyPullback ℓ a 1) G (rationalEllAdicCohomologyPullback ℓ j 1)
    (rationalEllAdicCohomologyPullback ℓ (s.inv ≫ j) 1) q
    (rationalEllAdicPullback_iso_intertwines s a b h ℓ G hG)
    (rationalEllAdicCohomologyPullback_comp s.inv j ℓ 1) hcore

private theorem properH1_intrinsicRange_of_structureMap
    {k K : Type uGeom} {F : Type uField₁} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme.{uGeom}} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C) (fU : U ⟶ Spec (.of k)) (hcompat : i ≫ c = fU)
    [hIntegral : IsIntegral (pullback (specMap k K) fU)]
    [hCompact : CompactSpace ↑(pullback (specMap k K) fU)]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) fU ⟶ M.C) [hOpen : IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) fU ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) fU)
    {Ω : Type uGeom} [Field Ω] [hAlgebra : Algebra (pullback (specMap k K) fU).functionField Ω]
    [IsSepClosed Ω] [hSepClosure : IsSepClosure (pullback (specMap k K) fU).functionField Ω]
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : K)) :
    let θ := coefficientBaseChangeIso k K fU (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    LinearMap.range (rationalEllAdicCohomologyPullback (p : ℕ) j 1) =
      LinearMap.scalarPowerCore (rationalEllAdicCohomologyPullback (p : ℕ) θ.inv 1)
        (Fintype.card k : ℚ_[p]) := by
  revert hIntegral hCompact j hOpen hj hproj hbase hAlgebra hSepClosure
  cases hcompat
  intro hIntegral hCompact j hOpen hj hproj hbase hAlgebra hSepClosure
  exact properH1_range_eq_scalarPowerCore c i M eC heC j hj hproj hbase (Ω := Ω) p hp

/-- The actual geometric-Frobenius operator intrinsically recognizes the
compactification image in the trace-formula presentation of open H¹. -/
theorem properH1_traceRange_eq_scalarPowerCore
    {k K : Type uGeom} {F : Type uField₁} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme.{uGeom}} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C) (fU : U ⟶ Spec (.of k)) (hcompat : i ≫ c = fU)
    [IsIntegral (pullback (specMap k K) fU)]
    [CompactSpace ↑(pullback (specMap k K) fU)]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) fU ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) fU ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) fU)
    {Ω : Type uGeom} [Field Ω] [Algebra (pullback (specMap k K) fU).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) fU).functionField Ω]
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : K)) :
    let _overU : U.Over (Spec (.of k)) := ⟨fU⟩
    LinearMap.range (rationalEllAdicCohomologyPullback (p : ℕ)
        ((pullbackSymmetry (specMap k K) fU).inv ≫ j) 1) =
      LinearMap.scalarPowerCore (finiteFieldFrobeniusRationalEllAdicCohomology k K U (p : ℕ) 1)
        (Fintype.card k : ℚ_[p]) := by
  intro _overU
  let b := specMap k K
  let s := pullbackSymmetry b fU
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  let θ := coefficientBaseChangeIso k K fU σ
  let τ : pullback fU b ⟶ pullback fU b := Scheme.constantFieldTwist k K U σ.symm
  exact pullbackIso_range_eq_scalarPowerCore s θ.inv τ
    (coefficientBaseChangeIso_inv_pullbackSymmetry k K U σ) (p : ℕ) j
    (finiteFieldFrobeniusRationalEllAdicCohomology k K U (p : ℕ) 1)
    (finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic k K U (p : ℕ) 1)
    (Fintype.card k : ℚ_[p])
    (properH1_intrinsicRange_of_structureMap c i fU hcompat M eC heC j hj hproj hbase
      (Ω := Ω) p hp)

end AnabelianGeometry.FiniteField
