/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.ArithmeticThreeStepCoverRepointing
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NormalThreeStepCoverConstants
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Construction of the corresponding number-field cover over the same constants -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact threeStepKernelCompact

/-- The target normal cover and its proper compactification are constructed
from the transported original open subgroup. Its full constants can be
identified with the source full constants inside the same closure. -/
theorem exists_matched_normalCover_over_commonConstants
    (k E K : Type) [Field k] [PerfectField k] [Field E] [Field K] [IsAlgClosed K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K] [_root_.IsGalois k K]
    {X Y D : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y] [IsIntegral D]
    (f : X ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper d]
    [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d]
    (j : Y ⟶ D) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    [GeometricallyConnected f] [GeometricallyConnected (j ≫ d)]
    (A : FiniteEtale X) [IsGalois A]
    (c : A.left ⟶ Spec (.of E)) [GeometricallyConnected c]
    (hc : A.hom ≫ f = c ≫ Spec.algebraMap k E)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y) (w : (fiber x).obj A) :
    let p₀ := arithmeticFundamentalGroupHom k K f x
    let q₀ := arithmeticFundamentalGroupHom k K (j ≫ d) y
    ∀ (Φ : ArithmeticThreeStepQuotient p₀.ker ≃ₜ* ArithmeticThreeStepQuotient q₀.ker)
      (_hΦ : ∀ z, arithmeticThreeStepProjection q₀ (Φ z) = arithmeticThreeStepProjection p₀ z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient p₀.ker)) [H.toSubgroup.Normal],
    arithmeticFirstKernel (arithmeticThreeStepProjection p₀).ker ≤ H.toSubgroup →
    MulAction.stabilizer π₁ᵉᵗ(x) w = (threeStepCoverPreimage p₀ H).toSubgroup →
    ∃ (B : FiniteEtale Y) (_ : IsGalois B) (v : (fiber y).obj B)
      (D' : Scheme) (d' : D' ⟶ Spec (.of E)) (i : B.left ⟶ D'),
      IsProper d' ∧ SmoothOfRelativeDimension 1 d' ∧ GeometricallyIntegral d' ∧
      IsOpenImmersion i ∧ GeometricallyIntegral (i ≫ d') ∧
      B.hom ≫ j ≫ d = (i ≫ d') ≫ Spec.algebraMap k E ∧
      MulAction.stabilizer π₁ᵉᵗ(y) v =
        (threeStepCoverPreimage q₀ (transportThreeStepCover p₀ q₀ Φ H)).toSubgroup := by
  intro p₀ q₀ Φ hΦ H hNormal hFirst hw
  let : Algebra k D.functionField := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve d
  let jM : Y ⟶ M.C := j
  let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion j)
  let : QuasiCompact jM := inferInstanceAs (QuasiCompact j)
  let : QuasiSeparated jM := inferInstanceAs (QuasiSeparated j)
  let H₂ := transportThreeStepCover p₀ q₀ Φ H
  let : H₂.toSubgroup.Normal := transportThreeStepCover_normal p₀ q₀ Φ H
  let : (threeStepCoverPreimage q₀ H₂).toSubgroup.Normal := threeStepCoverPreimage_normal q₀ H₂
  obtain ⟨B, hGalois, z, hz, eB, heB, hBdata⟩ :=
    exists_galoisCover_fullConstants_of_normalSubgroup_of_perfectField k K D.functionField
      M jM y (threeStepCoverPreimage q₀ H₂)
  let : IsGalois B := hGalois
  let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  let : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  let g := j ≫ d
  let : GeometricallyConnected g := inferInstanceAs (GeometricallyConnected (j ≫ d))
  let cB₀ : B.left ⟶ Spec (.of k) :=
    (show B.left ⟶ Y from B.hom) ≫ jM ≫ M.toBase
  let : Algebra k B.left.functionField := (baseToFunctionField cB₀).toAlgebra
  let E₂ := algebraicClosure k B.left.functionField
  let qB := connectedCoverGenericComposite B ≫ jM
  let jB := connectedCoverCompactificationInclusion jM B
  let : IsOpenImmersion jB := inferInstance
  obtain ⟨_, cB, σ, _, hProper, hSmooth, hGeom, _, hGeomOpen, hOpenComp, _⟩ := hBdata
  let : Algebra E₂ K := σ.toRingHom.toAlgebra
  let : IsScalarTower k E₂ K := IsScalarTower.of_algHom σ
  let : IsSepClosure E₂ K :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₂ K⟩
  let : GeometricallyIntegral (jB ≫ cB) := hGeomOpen
  let : GeometricallyConnected (jB ≫ cB) :=
    GeometricallyIrreducible.geometricallyConnected (jB ≫ cB)
  let v := (fiberObjEquivHom y B).symm (Over.homMk z hz)
  have hV : MulAction.stabilizer π₁ᵉᵗ(y) v = (threeStepCoverPreimage q₀ H₂).toSubgroup :=
    liftedFiberPoint_stabilizer_eq_of_groupEquiv y B z hz _ eB
      (fun a => (heB a).trans (pointedFundamentalGroupHom_apply B.hom z y hz a))
  let xA := A.left.genericExtensionMorphism (SeparableClosure A.left.functionField)
  let yB := B.left.genericExtensionMorphism (SeparableClosure B.left.functionField)
  let p := arithmeticFundamentalGroupHom k K f (xA ≫ A.hom)
  let q := arithmeticFundamentalGroupHom k K g (yB ≫ B.hom)
  have hFirst₂ := transportThreeStepCover_first p₀ q₀ Φ hΦ H hFirst
  obtain ⟨_, _, β₁, _, hβ₁, hHₙ, _, e₁, he₁⟩ :=
    exists_arithmetic_threeStep_normalCover_repointing k K f x A w xA H hFirst hw
  obtain ⟨_, _, β₂, _, hβ₂, _, _, e₂, he₂⟩ :=
    exists_arithmetic_threeStep_normalCover_repointing k K g y B v yB H₂ hFirst₂ hV
  let Hₙ := preimageOpenSubgroup (ContinuousMonoidHom.ofClass β₁) H
  let e := β₁.trans (Φ.trans β₂.symm)
  let : Hₙ.toSubgroup.Normal := hHₙ
  obtain ⟨he, _, ht⟩ := paired_threeStep_repointing_cover_transport
    p₀ q₀ p q β₁ β₂ hβ₁ hβ₂ Φ hΦ H
  obtain ⟨e₂ₙ, he₂ₙ⟩ := ht (fundamentalGroupHom B.hom yB) e₂ he₂
  obtain ⟨θ, _, _⟩ :=
    exists_unique_fullConstantAlgEquiv_of_normal_threeStep_cover_inclusions k E E₂ K
      f g c (jB ≫ cB) A.hom B.hom hc hOpenComp.symm xA yB e he Hₙ e₁ e₂ₙ he₁ he₂ₙ
  let τ : Spec (.of E₂) ≅ Spec (.of E) := Scheme.Spec.mapIso θ.toRingEquiv.toCommRingCatIso.op
  let d' : qB.normalization ⟶ Spec (.of E) := cB ≫ τ.hom
  have hτ : τ.hom ≫ Spec.algebraMap k E = Spec.algebraMap k E₂ := by
    change Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext θ.commutes
  let : IsProper cB := hProper
  let : SmoothOfRelativeDimension 1 cB := hSmooth
  have hG : MorphismProperty.RespectsIso (@GeometricallyIntegral : MorphismProperty Scheme) := by
    rw [GeometricallyIntegral.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  let hGeom' : GeometricallyIntegral d' :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral cB τ.hom).2 hGeom
  refine ⟨B, hGalois, v, qB.normalization, d', jB, inferInstance,
    smoothOfRelativeDimension_comp 1 0 cB τ.hom, hGeom', inferInstance,
    GeometricallyIntegral.comp_of_isOpenImmersion jB d', ?_, hV⟩
  change cB₀ = (jB ≫ cB ≫ τ.hom) ≫ Spec.algebraMap k E
  rw [Category.assoc, Category.assoc, hτ]
  exact hOpenComp.symm

end AnabelianGeometry.ArithmeticIsomorphisms
