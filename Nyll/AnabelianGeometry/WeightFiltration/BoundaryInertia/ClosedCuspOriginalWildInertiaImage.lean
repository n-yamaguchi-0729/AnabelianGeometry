/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspOriginalInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaHom

/-!
# Original wild inertia at a geometric cusp

The original and geometric inertia images at a contracted normalization prime agree.
Taking the canonical residual core in the common positive characteristic compares the
actual wild subgroups before passing to any tame or mixed quotient.
-/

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
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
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
/-- Over the actual constant base change, the original and geometric wild
inertia images at the same normalization prime agree. -/
theorem exists_native_closedCusp_wild_inertia_image
    (p : ℕ) [Fact p.Prime] [CharP k p]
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
    let y := fC (x₀.val (IsLocalRing.closedPoint κ))
    let A := C.presheaf.stalk y
    let R := v.val.toValuationSubring
    let _ : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed
        c y (M.constantPullbackProjection_isClosedPoint c eC (pointEquivClosedPoint M.toBase x₀))
    let : Algebra A Ω :=
      ((algebraMap C.functionField Ω).comp (algebraMap A C.functionField)).toAlgebra
    let : IsScalarTower A C.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let hchartPoint : xi ≫ u = ξ C.functionField Ω ≫ jarith :=
      (congrArg (fun t => t ≫ u) ((Category.comp_id xi).symm.trans hchart)).trans hpoint
    let a := pointedFundamentalGroupHom u xi (ξ C.functionField Ω ≫ jarith) hchartPoint
    let g := genericPlaceInertiaHom Y v.val (Q v) (by
      rw [hfield]
      exact (j.functionFieldMap_bijective_of_isOpenImmersion).2.comp M.ffEquiv.surjective)
    ∃ (Qa : Ideal (normalizationCommAlgCat A Ω)) (_ : Qa.IsMaximal),
      NormalizationPrimeContractsAlongAmbient Qa (Q v) ∧
      (actualNormalizationWildSubgroup R L Ω (Q v)).map (a.comp g).toMonoidHom =
        (actualNormalizationWildSubgroup A C.functionField Ω Qa).map
          ((fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).toMonoidHom.comp
            (actualNormalizationInertiaInclusion A C.functionField Ω Qa).hom') := by
  intro Y u xi hchart hpoint v fC y A R hA aAΩ tAFΩ hchartPoint a g
  let : IsDiscreteValuationRing A := hA
  let : Algebra A Ω := aAΩ
  let : IsScalarTower A C.functionField Ω := tAFΩ
  obtain ⟨Qa, hQa, hContract, hI⟩ := exists_native_closedCusp_inertia_image
    k κ c i M eC heC j hj hfield Q hk hF x₀ hx₀ jgeom jarith hchart hpoint
  let : Qa.IsMaximal := hQa
  change Ideal (normalizationCommAlgCat A Ω) at Qa
  let q : (actualNormalizationInertiaGroup A C.functionField Ω Qa).carrier →ₜ*
      π₁ᵉᵗ(ξ C.functionField Ω ≫ jarith) :=
    { toMonoidHom := (fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).toMonoidHom.comp
        (actualNormalizationInertiaInclusion A C.functionField Ω Qa).hom'
      continuous_toFun := (fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).continuous.comp
        continuous_subtypeVal }
  have hq : q.toMonoidHom.range =
      (Qa.inertia Gal(Ω/C.functionField)).map
        (fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).toMonoidHom := by
    change ((fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).toMonoidHom.comp
      (Qa.inertia Gal(Ω/C.functionField)).subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hg : g.toMonoidHom.range = genericPlaceInertia Y v.val (Q v) :=
    genericPlaceInertiaHom_range Y v.val (Q v) _
  have hm : g.toMonoidHom.range.map a.toMonoidHom = q.toMonoidHom.range :=
    (congrArg (Subgroup.map a.toMonoidHom) hg).trans (hI.trans hq.symm)
  let : Algebra k A := stalkAlgebra c y
  let : CharP (IsLocalRing.ResidueField A) p :=
    charP_of_injective_ringHom ((IsLocalRing.residue A).comp (algebraMap k A)).injective p
  let : CharP κ p := charP_of_injective_ringHom (algebraMap k κ).injective p
  let : CharP (IsLocalRing.ResidueField R) p :=
    charP_of_injective_ringHom ((IsLocalRing.residue R).comp (algebraMap κ R)).injective p
  have h := actualNormalizationWildSubgroup_map_map_eq_of_inertiaRange_map R L Ω (Q v) p
    A C.functionField Ω Qa g q a hm
  exact ⟨Qa, hQa, hContract, (Subgroup.map_map _ _ _).symm.trans h⟩

end AnabelianGeometry.WeightFiltration
