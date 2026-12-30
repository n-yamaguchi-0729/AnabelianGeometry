/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.AlgebraicCurves.Models.Ramification.FiniteCurveBoundaryMap
public import Nyll.AlgebraicCurves.Models.Ramification.PerfectCurveEtaleOfRamification
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.UnramifiedGenusCriterion

/-! # Finite maps of smooth proper curves of geometric genus one -/

@[expose] public section

noncomputable section

open AlgebraicCurve CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SmoothProperCurve

universe u

/-- Riemann–Hurwitz detects étaleness on the original finite morphism when both
of its smooth proper curves have function-field genus one. -/
theorem finiteFlat_etale_of_genusFF_eq_one
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [IsProper d] [SmoothOfRelativeDimension 1 d]
    (π : X ⟶ Y) (hπ : π ≫ d = c) [IsFinite π] [Surjective π] [Flat π]
    [LocallyOfFinitePresentation π]
    (hX : let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
      genusFF k X.functionField = 1)
    (hY : let _ : Algebra k Y.functionField := (baseToFunctionField d).toAlgebra
      genusFF k Y.functionField = 1) : Etale π := by
  let F := Y.functionField
  let E := X.functionField
  let _ : Algebra k F := (baseToFunctionField d).toAlgebra
  let _ : Algebra k E := (baseToFunctionField c).toAlgebra
  let M := literalCurveModel d
  let N := literalCurveModel c
  let p : N.C ⟶ M.C := π
  let _ : IsFinite p := (show IsFinite π from inferInstance)
  let _ : Flat p := (show Flat π from inferInstance)
  let _ : LocallyOfFinitePresentation p := (show LocallyOfFinitePresentation π from inferInstance)
  have hbase : p ≫ M.toBase = N.toBase := hπ
  have hs : Function.Surjective p := π.surjective
  let f := M.finiteCurveFieldMap N p hbase hs
  let _ : Algebra F E := algebraAlong f
  let _ : IsScalarTower k F E := isScalarTower_along f
  let _ : FiniteDimensional F E := M.finiteCurveFieldMap_finite N p hbase hs
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let _ : Algebra.IsSeparable F E := inferInstance
  let _ : IsCurveOver k F := (literalCurveModel_functionField_properties d).1
  let _ : Algebra.EssFiniteType k F := (literalCurveModel_functionField_properties d).2
  have hunramified : ∀ w : Place k E, w.ramificationIndex F = 1 := by
    apply (AnabelianGeometry.GeometricFundamentalGroup.unramified_iff_genus_equality
      (K := k) (F := F) (E := E)).mpr
    change 2 * (genusFF k X.functionField : ℤ) - 2 =
      (Module.finrank F E : ℤ) * (2 * (genusFF k Y.functionField : ℤ) - 2)
    rw [hX, hY]
    norm_num
  exact M.finiteFlat_etale_of_ramificationIndex_eq_one_of_perfectField N p
    (M.finiteCurveFieldMap_generic N p hbase hs) hunramified

/-- A finite surjective flat map of geometrically integral smooth proper curves
of geometric genus one in characteristic zero is étale over the original field. -/
theorem finiteFlat_etale_of_geometricGenus_eq_one
    {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [IsProper d] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (π : X ⟶ Y) (hπ : π ≫ d = c) [IsFinite π] [Surjective π] [Flat π]
    [LocallyOfFinitePresentation π]
    (hX : geometricGenus k c = 1) (hY : geometricGenus k d = 1) : Etale π := by
  let K := AlgebraicClosure k
  let b := specMap k K
  let X' := pullback c b
  let Y' := pullback d b
  let c' : X' ⟶ Spec (.of K) := pullback.snd c b
  let d' : Y' ⟶ Spec (.of K) := pullback.snd d b
  let π' : X' ⟶ Y' := pullback.lift (pullback.fst c b ≫ π) c' (by
    rw [Category.assoc, hπ, pullback.condition])
  have h₁ : π' ≫ pullback.fst d b = pullback.fst c b ≫ π := pullback.lift_fst _ _ _
  have h₂ : π' ≫ d' = c' := pullback.lift_snd _ _ _
  have houter : IsPullback (π' ≫ d') (pullback.fst c b) b (π ≫ d) := by
    rw [h₂, hπ]
    exact (IsPullback.of_hasPullback c b).flip
  have hsq := houter.of_right h₁ (IsPullback.of_hasPullback d b).flip
  let _ : IsIntegral X' := isIntegral_pullback_Spec_field b
  let _ : IsIntegral Y' := isIntegral_pullback_Spec_field b
  let _ : IsProper c' := inferInstanceAs (IsProper (pullback.snd c b))
  let _ : IsProper d' := inferInstanceAs (IsProper (pullback.snd d b))
  let _ : SmoothOfRelativeDimension 1 c' :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c b))
  let _ : SmoothOfRelativeDimension 1 d' :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd d b))
  let _ : IsFinite π' :=
    MorphismProperty.of_isPullback (P := @IsFinite) hsq.flip inferInstance
  let _ : Flat π' :=
    MorphismProperty.of_isPullback (P := @Flat) hsq.flip inferInstance
  let _ : Surjective π' :=
    MorphismProperty.of_isPullback (P := @Surjective) hsq.flip inferInstance
  let _ : LocallyOfFinitePresentation π' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hsq.flip inferInstance
  have hX' := (geometricGenus_eq_genusFF_baseChange k c K).symm.trans hX
  have hY' := (geometricGenus_eq_genusFF_baseChange k d K).symm.trans hY
  have he : Etale π' := finiteFlat_etale_of_genusFF_eq_one c' d' π' h₂ hX' hY'
  let _ : Surjective b := ⟨fun y => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ y⟩⟩
  let _ : Flat b := by
    have : Subsingleton ↥(Spec (CommRingCat.of k)) :=
      (inferInstance : Subsingleton (PrimeSpectrum k))
    have : IsIntegral (Spec (CommRingCat.of k)) := inferInstance
    infer_instance
  have hcov : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst d b) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq hcov he

end AlgebraicGeometry.SmoothProperCurve
