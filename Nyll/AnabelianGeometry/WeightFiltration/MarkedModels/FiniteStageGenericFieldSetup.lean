module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteStageGeometricCover
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedConstantGenericAmbient

/-! # The original separable ambient field of a pointed top cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open AnabelianGeometry.WeightFiltration

namespace AlgebraicGeometry.FiniteEtale

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  [IsSepClosed κ] (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))

local notation "b" => Spec.algebraMap k E
local notation "ψ" => Spec.algebraMap E κ
local notation "φ" => Spec.algebraMap k κ
local notation "dE" => Limits.pullback.fst b f
local notation "aE" => Limits.pullback.snd b f

variable (W : FiniteEtale (Limits.pullback (Spec.algebraMap k E) f))

local notation "d" => W.hom ≫ dE
local notation "Yg" => (Limits.pullback ψ d : Scheme)
local notation "pW" => Limits.pullback.snd ψ d
local notation "pκ" => Limits.pullback.fst ψ d
local notation "p" => finiteStageGeometricCoverMap k κ E f W

omit [IsSepClosure k κ] [IsSepClosed κ] [IsIntegral X]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))] in
/-- The geometric top-cover map retains the literal coefficient coordinate. -/
theorem finiteStageGeometricCoverMap_comp_coefficient :
    p ≫ Limits.pullback.fst φ f = pκ := by
  let q := coefficientModelMap ψ dE W.hom
  let i := constantFieldTowerIso k κ E X f
  change (q ≫ i.hom) ≫ Limits.pullback.fst φ f = _
  exact (Category.assoc q i.hom _).trans
    ((congrArg (fun t => q ≫ t) (constantFieldTowerIso_hom_fst k κ E X f)).trans
      (Limits.pullback.lift_fst _ _ _))

/-- The actual finite-stage point and its actual geometric lift use the same
separable ambient field, with the structure-map algebras and their towers. -/
theorem exists_alignedFiniteStageGenericFieldSetup
    [IsIntegral W.left] [IsIntegral (Limits.pullback (Spec.algebraMap E κ) (W.hom ≫ dE) : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    (hbase : X.genericExtensionMorphism Ω ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
      ((nonempty_fiber_iso (X.genericExtensionMorphism Ω ≫ f) (ξ k κ)).some).symm)
    (y : Spec (.of Ω) ⟶ W.left)
    (hy : y ≫ W.hom = arithmeticConstantFieldLift k E κ f (X.genericExtensionMorphism Ω))
    (z : Spec (.of Ω) ⟶ Yg) (hz : z ≫ pW = y)
    (xg : Spec (.of Ω) ⟶ Limits.pullback φ f)
    (hzp : z ≫ p = xg) (hκ : xg ≫ Limits.pullback.fst φ f = ξ κ Ω) :
    let _intW : IsIntegral ((𝟭 Scheme).obj W.left) := inferInstanceAs (IsIntegral W.left)
    ∃ (hW : DenseRange (W.hom ≫ aE)) (hY : DenseRange pW)
      (iW : W.left.functionField →+* Ω) (iY : (Yg).functionField →+* Ω),
      let _AWΩ : Algebra W.left.functionField Ω := iW.toAlgebra
      let _AYΩ : Algebra (Yg).functionField Ω := iY.toAlgebra
      let _AXW : Algebra X.functionField W.left.functionField :=
        ((W.hom ≫ aE).denseFieldMap hW).toAlgebra
      let _AWY : Algebra W.left.functionField (Yg).functionField :=
        ((pW).denseFieldMap hY).toAlgebra
      let _AEW : Algebra E W.left.functionField := (baseToFunctionField d).toAlgebra
      let _AκY : Algebra κ (Yg).functionField := (baseToFunctionField pκ).toAlgebra
      W.left.genericExtensionMorphism Ω = y ∧ IsSepClosure W.left.functionField Ω ∧
        IsScalarTower X.functionField W.left.functionField Ω ∧
        IsScalarTower E W.left.functionField Ω ∧ y ≫ d = ξ E Ω ∧
        (Yg).genericExtensionMorphism Ω = z ∧ IsSepClosure (Yg).functionField Ω ∧
        IsScalarTower W.left.functionField (Yg).functionField Ω ∧
        IsScalarTower κ (Yg).functionField Ω ∧ z ≫ pκ = ξ κ Ω := by
  intro _intW
  let : IsFiniteEtale aE :=
    MorphismProperty.pullback_snd (P := (show MorphismProperty Scheme from @IsFiniteEtale))
      b f inferInstance
  let : IsFiniteEtale W.hom := W.prop
  let : IsIntegralHom (W.hom ≫ aE) := inferInstance
  have hyX : y ≫ (W.hom ≫ aE) = X.genericExtensionMorphism Ω :=
    (Category.assoc y W.hom aE).symm.trans
      ((congrArg (fun t : Spec (.of Ω) ⟶ Limits.pullback b f => t ≫ aE) hy).trans
        (arithmeticConstantFieldLift_comp k E κ f (X.genericExtensionMorphism Ω)))
  obtain ⟨hW, iW, hWy, hXWΩ, hsepW⟩ :=
    exists_separableGenericPointAlgebra_of_integral (W.hom ≫ aE) y hyX
  let _AWΩ : Algebra W.left.functionField Ω := iW.toAlgebra
  let _SepW : IsSepClosure W.left.functionField Ω := hsepW
  let : IsIntegralHom ψ := algebraicCoefficient_specMap_isIntegral E κ
  let : IsIntegralHom pW := inferInstance
  obtain ⟨hY, iY, hYz, hWYΩ, hsepY⟩ :=
    exists_separableGenericPointAlgebra_of_integral (X := W.left) (Y := Yg)
      pW z (hz.trans hWy.symm)
  let _AYΩ : Algebra (Yg).functionField Ω := iY.toAlgebra
  have hstage := arithmeticConstantFieldLift_coefficient_eq_of_alignedComparison
    k E κ Ω f (X.genericExtensionMorphism Ω) hbase halign
  have hyE : y ≫ d = ξ E Ω := (Category.assoc y W.hom dE).symm.trans
    ((congrArg (fun t : Spec (.of Ω) ⟶ Limits.pullback b f => t ≫ dE) hy).trans
      (hstage.trans (fieldGeometricPoint_comp E κ Ω)))
  have hzκ : z ≫ pκ = ξ κ Ω :=
    (congrArg (fun t => z ≫ t) (finiteStageGeometricCoverMap_comp_coefficient k κ E f W)).symm.trans
      ((Category.assoc z p (Limits.pullback.fst φ f)).symm.trans
        ((congrArg (fun t => t ≫ Limits.pullback.fst φ f) hzp).trans hκ))
  have hEWΩ := genericExtensionMorphism_scalarTower_of_coefficient (Y := W.left) d
    ((congrArg (fun t => t ≫ d) hWy).trans hyE)
  have hκYΩ := genericExtensionMorphism_scalarTower_of_coefficient (Y := Yg) pκ
    ((congrArg (fun t => t ≫ pκ) hYz).trans hzκ)
  exact ⟨hW, hY, iW, iY, hWy, hsepW, hXWΩ, hEWΩ, hyE, hYz, hsepY, hWYΩ, hκYΩ, hzκ⟩

end AlgebraicGeometry.FiniteEtale
