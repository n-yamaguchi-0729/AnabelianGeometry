/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspOriginalWildInertiaImage
public import Nyll.AnabelianGeometry.WeightFiltration.GenericPlaceWildChartImage
public import Mathlib.Logic.Function.Basic

/-! # Wild inertia at a contracted prime in the original charts -/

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
    [Algebra k C.functionField] [Algebra C.functionField L] [Algebra C.functionField Ω]
    [IsScalarTower C.functionField L Ω] [IsScalarTower k C.functionField Ω]
    [IsSepClosure C.functionField Ω] [IsGalois C.functionField Ω]
    (hk : algebraMap k C.functionField = baseToFunctionField c)
    (hF : algebraMap C.functionField L = M.constantBaseEmbedding c eC)

private theorem pointedId_comp
    {X Y : Scheme} [IsIntegral Y] {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (f : Y ⟶ X) (x y : Spec (.of Λ) ⟶ Y) (z : Spec (.of Λ) ⟶ X)
    (hxy : x ≫ 𝟙 Y = y) (hyz : y ≫ f = z) (hxz : x ≫ f = z) :
    (pointedFundamentalGroupHom f y z hyz).toMonoidHom.comp
        (pointedFundamentalGroupHom (𝟙 Y) x y hxy).toMonoidHom =
      (pointedFundamentalGroupHom f x z hxz).toMonoidHom := by
  have h : x = y := (Category.comp_id x).symm.trans hxy
  cases h
  rw [pointedFundamentalGroupHom_id]
  apply MonoidHom.ext
  intro g
  rfl

include heC hj hfield hk hF in
/-- At the original geometric and arithmetic generic charts, the chosen
wild image projects to the wild image of its contracted prime. -/
theorem exists_native_closedCusp_wild_image_in_charts
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (x₀ : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase)
    (hx₀ : M.pointEquivPlace x₀ ∈ M.openBoundaryPlaces j)
    (jgeom : Spec (.of L) ⟶ pullback (specMap k κ) (i ≫ c))
    (jarith : Spec (.of C.functionField) ⟶ U) :
    let Y := pullback (specMap k κ) (i ≫ c)
    let u := pullback.snd (specMap k κ) (i ≫ c)
    let v : M.openBoundaryPlaces j := ⟨M.pointEquivPlace x₀, hx₀⟩
    let R := v.val.toValuationSubring
    let y := (eC.hom ≫ pullback.fst c (specMap k κ)) (x₀.val (IsLocalRing.closedPoint κ))
    let A := C.presheaf.stalk y
    let _ : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed
        c y (M.constantPullbackProjection_isClosedPoint c eC (pointEquivClosedPoint M.toBase x₀))
    let _ : Algebra A Ω :=
      ((algebraMap C.functionField Ω).comp (algebraMap A C.functionField)).toAlgebra
    let _ : IsScalarTower A C.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (normalizationCommAlgCat R Ω)) (_ : Q.IsMaximal)
      (_hchart : Y.genericExtensionMorphism Ω ≫ 𝟙 Y = ξ L Ω ≫ jgeom)
      (hpoint : (ξ L Ω ≫ jgeom) ≫ u = ξ C.functionField Ω ≫ jarith),
    let a := pointedFundamentalGroupHom u
      (ξ L Ω ≫ jgeom) (ξ C.functionField Ω ≫ jarith) hpoint
    ∃ (Qa : Ideal (normalizationCommAlgCat A Ω)) (_ : Qa.IsMaximal),
      NormalizationPrimeContractsAlongAmbient Qa Q ∧
      ((actualNormalizationWildSubgroup R L Ω Q).map
        ((fieldSourceAbsoluteGaloisHom L Ω jgeom).toMonoidHom.comp
          (actualNormalizationInertiaInclusion R L Ω Q).hom')).map a.toMonoidHom =
        (actualNormalizationWildSubgroup A C.functionField Ω Qa).map
          ((fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).toMonoidHom.comp
            (actualNormalizationInertiaInclusion A C.functionField Ω Qa).hom') := by
  classical
  intro Y u v R y A hA aAΩ tAFΩ Q hQ hchart hpoint a
  let T (w : M.openBoundaryPlaces j) := normalizationCommAlgCat w.val.toValuationSubring Ω
  let f (w : M.openBoundaryPlaces j) : MaximalSpectrum (T w) := by
    let : Nontrivial (T w) :=
      inferInstanceAs (Nontrivial (integralClosure w.val.toValuationSubring Ω))
    exact ⟨Classical.choose (Ideal.exists_maximal (T w)),
      Classical.choose_spec (Ideal.exists_maximal (T w))⟩
  let P := Function.update f v (⟨Q, hQ⟩ : MaximalSpectrum (T v))
  let Q' (w : M.openBoundaryPlaces j) : Ideal (T w) := (P w).asIdeal
  have : ∀ w, (Q' w).IsMaximal := fun w => (P w).isMaximal
  have hQ' : Q' v = Q :=
    congrArg (fun I : MaximalSpectrum (T v) => I.asIdeal) (Function.update_self v ⟨Q, hQ⟩ f)
  let xi := Y.genericExtensionMorphism Ω
  let hxy : xi ≫ u = ξ C.functionField Ω ≫ jarith :=
    (congrArg (fun t => t ≫ u) ((Category.comp_id xi).symm.trans hchart)).trans hpoint
  let a₀ := pointedFundamentalGroupHom u xi (ξ C.functionField Ω ≫ jarith) hxy
  let d := pointedFundamentalGroupHom (𝟙 Y) xi (ξ L Ω ≫ jgeom) hchart
  have hcomp : a.toMonoidHom.comp d.toMonoidHom = a₀.toMonoidHom :=
    pointedId_comp u xi (ξ L Ω ≫ jgeom) (ξ C.functionField Ω ≫ jarith) hchart hpoint hxy
  have hsurj : Function.Surjective (algebraMap L Y.functionField) := by
    rw [hfield]
    exact (j.functionFieldMap_bijective_of_isOpenImmersion).2.comp M.ffEquiv.surjective
  have hW := exists_native_closedCusp_wild_inertia_image
    k κ c i M eC heC j hj hfield Q' hk hF p x₀ hx₀ jgeom jarith hchart hpoint
  let : IsDiscreteValuationRing A := hA
  let : Algebra A Ω := aAΩ
  let : IsScalarTower A C.functionField Ω := tAFΩ
  obtain ⟨Qa, hQa, hContract, hI⟩ := hW
  have : Qa.IsMaximal := hQa
  let : CharP κ p := charP_of_injective_ringHom (algebraMap k κ).injective p
  have : CharP (IsLocalRing.ResidueField R) p :=
    charP_of_injective_ringHom ((IsLocalRing.residue R).comp (algebraMap κ R)).injective p
  have hContract' : NormalizationPrimeContractsAlongAmbient Qa Q := hQ' ▸ hContract
  refine ⟨Qa, hQa, hContract', ?_⟩
  let W (I : Ideal (T v)) [I.IsMaximal] := actualNormalizationWildSubgroup R L Ω I
  let g (I : Ideal (T v)) [I.IsMaximal] :
      (actualNormalizationInertiaGroup R L Ω I).carrier →ₜ* π₁ᵉᵗ(xi) :=
    genericPlaceInertiaHom Y v.val I hsurj
  let S (I : Ideal (T v)) [I.IsMaximal] :
      Subgroup (π₁ᵉᵗ(ξ C.functionField Ω ≫ jarith)) :=
    (W I).map (a₀.comp (g I)).toMonoidHom
  have hS (I J : Ideal (T v)) [I.IsMaximal] [J.IsMaximal] (h : I = J) : S I = S J := by
    subst J
    rfl
  have hI' : S (Q' v) =
      (actualNormalizationWildSubgroup A C.functionField Ω Qa).map
        ((fieldSourceAbsoluteGaloisHom C.functionField Ω jarith).toMonoidHom.comp
          (actualNormalizationInertiaInclusion A C.functionField Ω Qa).hom') := hI
  let gQ := g Q
  have hg : (W Q).map (d.comp gQ).toMonoidHom =
      (W Q).map ((fieldSourceAbsoluteGaloisHom L Ω jgeom).toMonoidHom.comp
        (actualNormalizationInertiaInclusion R L Ω Q).hom') :=
    genericPlaceWild_pointed_chart_image Y v.val Q p hsurj jgeom hchart
  rw [← hg, Subgroup.map_map]
  have hM : a.toMonoidHom.comp (d.comp gQ).toMonoidHom = (a₀.comp gQ).toMonoidHom :=
    (MonoidHom.comp_assoc gQ.toMonoidHom d.toMonoidHom a.toMonoidHom).symm.trans
      (congrArg (fun m => m.comp gQ.toMonoidHom) hcomp)
  exact (congrArg (Subgroup.map · (W Q)) hM).trans
    ((hS (Q' v) Q hQ').symm.trans hI')

end AnabelianGeometry.WeightFiltration
