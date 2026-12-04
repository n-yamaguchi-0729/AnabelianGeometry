/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspGeometricInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspAmbientContraction
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspNormalizationContraction
public import Nyll.SchemeTheory.LocalGeometry.ClosedCuspOriginalResidueField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspTensorAlgebras
public import Nyll.AlgebraicCurves.Models.Ramification.GeometricCuspValuationResidue
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AlgebraicCurves.Models.ConstantExtension.BaseGeneration
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # Closed cusp inertia under geometric base change -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia AnabelianGeometry.CuspidalInertia
open ProCGroups ProCGroups.ProC NeronModelInfra
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

variable
    (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    [IsAlgClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C)
    [IsIntegral (pullback (specMap k κ) (i ≫ c))]
    {L : Type} [Field L] [Algebra κ L]
    (M : CurveModel κ L)
    (eC : M.C ≅ pullback c (specMap k κ))
    (heC : eC.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : pullback (specMap k κ) (i ≫ c) ⟶ M.C)
    [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra L (pullback (specMap k κ) (i ≫ c)).functionField]
    (hfield : algebraMap L (pullback (specMap k κ) (i ≫ c)).functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [Algebra L Ω] [IsScalarTower L (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure L Ω] [IsGalois L Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω] [IsScalarTower κ L Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring L Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    [Algebra k C.functionField] [Algebra C.functionField L] [Algebra C.functionField Ω]
    [IsScalarTower C.functionField L Ω] [IsScalarTower k C.functionField Ω]
    [IsSepClosure C.functionField Ω] [IsGalois C.functionField Ω]
    (hk : algebraMap k C.functionField = baseToFunctionField c)
    (hF : algebraMap C.functionField L = M.constantBaseEmbedding c eC)

include heC hj hfield hk hF in
/-- At the actual constant-base-change cusp, the geometric inertia image
in the original arithmetic fundamental group is the inertia image of the
contracted normalization prime. The coefficient field can have positive characteristic. -/
theorem exists_native_closedCusp_inertia_image
    (x₀ : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase)
    (hx₀ : M.pointEquivPlace x₀ ∈ M.openBoundaryPlaces j)
    (jgeom : Spec (.of L) ⟶ pullback (specMap k κ) (i ≫ c))
    (jarith : Spec (.of C.functionField) ⟶ U) :
    let Y := pullback (specMap k κ) (i ≫ c)
    let u := pullback.snd (specMap k κ) (i ≫ c)
    let xi := Y.genericExtensionMorphism Ω
    ∀ (hchart : xi ≫ 𝟙 Y = ξ L Ω ≫ jgeom)
      (hpoint : (ξ L Ω ≫ jgeom) ≫ u = ξ C.functionField Ω ≫ jarith),
    let v : M.openBoundaryPlaces j := ⟨M.pointEquivPlace x₀, hx₀⟩
    let fC := eC.hom ≫ pullback.fst c (specMap k κ)
    let A := C.presheaf.stalk (fC (x₀.val (IsLocalRing.closedPoint κ)))
    let : Algebra A Ω :=
      ((algebraMap C.functionField Ω).comp (algebraMap A C.functionField)).toAlgebra
    let : IsScalarTower A C.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let hchartPoint : xi ≫ u = ξ C.functionField Ω ≫ jarith :=
      (congrArg (fun t => t ≫ u) ((Category.comp_id xi).symm.trans hchart)).trans hpoint
    let a := (pointedFundamentalGroupHom u xi (ξ C.functionField Ω ≫ jarith)
      hchartPoint).toMonoidHom
    ∃ Qa : Ideal (normalizationCommAlgCat A Ω), Qa.IsMaximal ∧
      NormalizationPrimeContractsAlongAmbient Qa (Q v) ∧
      (genericPlaceInertia Y v.val (Q v)).map a =
        (Qa.inertia Gal(Ω/C.functionField)).map
          (fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).toMonoidHom := by
  intro Y u xi hchart hpoint v fC A aAΩ tAFΩ hchartPoint a
  let x := pointEquivClosedPoint M.toBase x₀
  let y := fC x.val
  let F := C.functionField
  let : Algebra k A := stalkAlgebra c y
  let B := A ⊗[k] κ
  let R := v.val.toValuationSubring
  let V : M.C.presheaf.stalk x.val ≃+* R := M.stalkValuationEquiv x
  have hClosed : IsClosed ({y} : Set C) := M.constantPullbackProjection_isClosedPoint c eC x
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c y hClosed
  have hkAF : IsScalarTower k A F :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap k C.functionField a = _
      rw [hk]
      exact baseToFunctionField_apply_eq_algebraMap_stalk c y a
  have : IsScalarTower k A Ω := IsScalarTower.to₁₂₄ k A F Ω
  obtain ⟨P, hP, aBR, _, hloc, hBRL, hfrac, hStalk⟩ := M.exists_closedCuspTensorAlgebras c eC x
  change Ideal B at P
  have : P.IsMaximal := hP
  let : Algebra B R := aBR
  let : Algebra B L := ((algebraMap R L).comp (algebraMap B R)).toAlgebra
  have : IsLocalization.AtPrime R P := hloc
  have : IsScalarTower B R L := hBRL
  have : IsFractionRing B L := hfrac
  let : Algebra B Ω := ((algebraMap L Ω).comp (algebraMap B L)).toAlgebra
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B R Ω := IsScalarTower.to₁₂₄ B R L Ω
  have hAB (a : A) : algebraMap B L (algebraMap A B a) =
      algebraMap F L (algebraMap A F a) := by
    have ha : algebraMap B R (algebraMap A B a) = V ((fC.stalkMap x.val).hom a) := by
      have hh := congrArg V (hStalk a)
      exact (V.apply_symm_apply _).symm.trans hh
    calc
      algebraMap B L (algebraMap A B a) =
          algebraMap R L (V ((fC.stalkMap x.val).hom a)) :=
        congrArg (algebraMap R L) ha
      _ = M.constantBaseEmbedding c eC (algebraMap A F a) :=
        (M.stalkValuationEquiv_coe x ((fC.stalkMap x.val).hom a)).trans
          (M.constantBaseEmbedding_stalk c eC x.val a).symm
      _ = algebraMap F L (algebraMap A F a) := (DFunLike.congr_fun hF _).symm
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun a => by
    calc
      algebraMap A Ω a = algebraMap F Ω (algebraMap A F a) := rfl
      _ = algebraMap L Ω (algebraMap F L (algebraMap A F a)) :=
        IsScalarTower.algebraMap_apply F L Ω _
      _ = algebraMap B Ω (algebraMap A B a) := congrArg (algebraMap L Ω) (hAB a).symm
  let Qa := (Q v).comap (normalizationIntegralLocalizedBaseRingMap A B R Ω)
  obtain ⟨hQa, hOver, hQ⟩ :=
    normalizationIntegralLocalizedBase_prime_contract_data A B R L Ω P (Q v)
  have : Qa.IsMaximal := hQa
  have hGen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤ :=
    (congrArg (fun f : F →+* L => IntermediateField.adjoin κ (Set.range f)) hF).trans
      (M.adjoin_constantBaseEmbedding_eq_top c eC heC)
  have hcoeffPoint : (x₀.val ≫ fC) ≫ c = specMap k κ := by
    have hfC : fC ≫ c = M.toBase ≫ specMap k κ := by
      change (eC.hom ≫ pullback.fst c (specMap k κ)) ≫ c = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, heC]
    rw [Category.assoc, hfC, ← Category.assoc, x₀.property, Category.id_comp]
  have hUnder : Qa.under A = IsLocalRing.maximalIdeal A :=
    normalizationResidueBaseIdeal_eq_maximalIdeal A Ω Qa
  have : Algebra.IsAlgebraic k (A ⧸ Qa.under A) := by
    rw [hUnder]
    exact Scheme.stalkResidue_isAlgebraic_of_algebraicPoint c (x₀.val ≫ fC) hcoeffPoint
  have hsurj : Function.Surjective (algebraMap L Y.functionField) := by
    rw [hfield]
    exact (j.functionFieldMap_bijective_of_isOpenImmersion).2.comp M.ffEquiv.surjective
  have hI := closedCusp_original_place_inertia_image
    k A B F κ L Ω v.val P Qa hOver hGen hsurj u jgeom jarith hchart hpoint
  refine ⟨Qa, hQa, normalizationPrimeContractsAlongAmbient_comap
    (normalizationIntegralLocalizedBaseRingMap A B R Ω)
    (normalizationIntegralLocalizedBaseRingMap_toAmbient A B R Ω) (Q v), ?_⟩
  rw [← hQ]
  exact hI

end AnabelianGeometry.WeightFiltration
