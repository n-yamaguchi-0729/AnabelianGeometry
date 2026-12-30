/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericPlaceInertiaChartImage
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointSourceWildInertia

/-! # Wild inertia in the prescribed geometric field chart -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicCurve
open AlgebraicGeometry.FiniteEtale SchemeTheory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

/-- The wild subgroup of the same place is represented by its original field-source
image after the specified geometric base-point identification. -/
theorem genericPlaceWild_pointed_chart_image
    {k F : Type} [Field k] [Field F] [Algebra k F]
    (Y : Scheme) [IsIntegral Y] [Algebra F Y.functionField]
    {Ω : Type} [Field Ω] [Algebra Y.functionField Ω] [Algebra F Ω]
    [IsScalarTower F Y.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    (p : Place k F) [Algebra p.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring F Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (r : ℕ) [Fact r.Prime] [CharP (IsLocalRing.ResidueField p.toValuationSubring) r]
    (hsurj : Function.Surjective (algebraMap F Y.functionField))
    (jF : Spec (.of F) ⟶ Y)
    (hpoint : Y.genericExtensionMorphism Ω ≫ 𝟙 Y = ξ F Ω ≫ jF) :
    let xi := Y.genericExtensionMorphism Ω
    let i := pointedFundamentalGroupHom (𝟙 Y) xi (ξ F Ω ≫ jF) hpoint
    (actualNormalizationWildSubgroup p.toValuationSubring F Ω Q).map
        (i.comp (genericPlaceInertiaHom Y p Q hsurj)).toMonoidHom =
      (actualNormalizationWildSubgroup p.toValuationSubring F Ω Q).map
        ((fieldSourceAbsoluteGaloisHom F Ω jF).toMonoidHom.comp
          (actualNormalizationInertiaInclusion p.toValuationSubring F Ω Q).hom') := by
  intro xi i
  let R := p.toValuationSubring
  let g := genericPlaceInertiaHom Y p Q hsurj
  let a := fieldSourceAbsoluteGaloisHom F Ω jF
  let f : (actualNormalizationInertiaGroup R F Ω Q).carrier →ₜ* π₁ᵉᵗ(ξ F Ω ≫ jF) :=
    { toMonoidHom := a.toMonoidHom.comp (actualNormalizationInertiaInclusion R F Ω Q).hom'
      continuous_toFun := a.continuous.comp continuous_subtypeVal }
  have hf : f.toMonoidHom.range = (Q.inertia Gal(Ω/F)).map a.toMonoidHom := by
    change (a.toMonoidHom.comp (Q.inertia Gal(Ω/F)).subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have h : g.toMonoidHom.range.map i.toMonoidHom = f.toMonoidHom.range :=
    (congrArg (Subgroup.map i.toMonoidHom) (genericPlaceInertiaHom_range Y p Q hsurj)).trans
      ((genericPlaceInertia_pointed_chart_image Y p Q hsurj jF hpoint).trans hf.symm)
  have hW := actualNormalizationWildSubgroup_map_map_eq_of_inertiaRange_map
    R F Ω Q r R F Ω Q g f i h
  exact (Subgroup.map_map _ _ _).symm.trans hW

end AnabelianGeometry.WeightFiltration
