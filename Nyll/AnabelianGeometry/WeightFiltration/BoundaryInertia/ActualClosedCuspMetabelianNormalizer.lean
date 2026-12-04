/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.AlignedClosedCuspNormalizer
public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspGeometricInertia
public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspStalkResiduePoint
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveInertiaMetabelianNormalizer
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianInertiaNormalizerBoundaryLabel
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SemilinearBoundaryPointFixed

/-! # The actual arithmetic metabelian decomposition of a closed cusp -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia AnabelianGeometry.CuspidalInertia
open AnabelianGeometry.GeometricFundamentalGroup ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace
  normalizationCommAlgGaloisAction normalizationInertiaImageAction

local instance compactClosedCuspKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (f : A →ₜ* B) :
    CompactSpace f.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker f).isClosedEmbedding_subtypeVal.compactSpace

/-- Changing to the same generic point keeps arithmetic projection and its alignment. -/
theorem closedCusp_aligned_chart_point_data
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosed Ω] {U : Scheme} [IsIntegral U]
    (f : U ⟶ Spec (.of k)) (y x : Spec (.of Ω) ⟶ U) (h : y = x)
    (hx : x ≫ f = ξ k Ω)
    (ha : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) :
    let hy : y ≫ f = ξ k Ω := (congrArg (fun t => t ≫ f) h).trans hx
    let t := pointedFundamentalGroupHom (𝟙 U) y x ((Category.comp_id y).trans h)
    (arithmeticFundamentalGroupHom k κ f x).toMonoidHom.comp t.toMonoidHom =
      (arithmeticFundamentalGroupHom k κ f y).toMonoidHom ∧
    fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hy)).symm =
      ((nonempty_fiber_iso (y ≫ f) (ξ k κ)).some).symm := by
  intro hy t
  subst x
  refine ⟨?_, ha⟩
  dsimp only [t]
  rw [pointedFundamentalGroupHom_id y]
  rfl

private theorem pointed_chart_then_actual
    {U Y : Scheme} [IsIntegral U] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (f : Y ⟶ U) (x : Spec (.of Ω) ⟶ Y) (y : Spec (.of Ω) ⟶ U) (h : x ≫ f = y) :
    (pointedFundamentalGroupHom (𝟙 U) y (x ≫ f)
      ((Category.comp_id y).trans h.symm)).toMonoidHom.comp
        (pointedFundamentalGroupHom f x y h).toMonoidHom =
      (fundamentalGroupHom f x).toMonoidHom := by
  subst y
  rw [pointedFundamentalGroupHom_id (x ≫ f)]
  rfl

variable
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) (i : U ⟶ C)
    [IsIntegral (pullback (specMap k κ) (i ≫ c))]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c))]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c))]
    [CompactSpace ↑(pullback (specMap k κ) (i ≫ c))]
    {L : Type} [Field L] [Algebra κ L] [IsCurveOver κ L]
    (M : CurveModel κ L)
    (eC : M.C ≅ pullback c (specMap k κ))
    (heC : eC.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : pullback (specMap k κ) (i ≫ c) ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k κ) = pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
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
    [∀ p : M.openBoundaryPlaces j, IsScalarTower κ p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j, Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    (v : M.openBoundaryPlaces j)

variable (A B F : Type)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [Field F]
    [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra B v.val.toValuationSubring]
    [Algebra B L] [IsFractionRing B L] [Algebra F L] [Algebra F Ω] [IsGalois F Ω]
    [IsSepClosure F Ω] [Algebra A Ω] [Algebra B Ω]
    [IsScalarTower A B Ω] [IsScalarTower B v.val.toValuationSubring Ω]
    [IsScalarTower k A Ω] [IsScalarTower A F Ω] [IsScalarTower k F Ω]
    [IsScalarTower B L Ω] [IsScalarTower F L Ω]
    (P : Ideal B) [P.IsPrime] [IsLocalization.AtPrime v.val.toValuationSubring P]
    (Qa : Ideal (normalizationCommAlgCat A Ω)) [Qa.IsMaximal]
    [Algebra.IsAlgebraic k (A ⧸ Qa.under A)]
    (hP : (Qa.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom).LiesOver P)
    (hQ : Q v = (Qa.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom).map
      (normalizationBaseLocalizationRingMap B v.val.toValuationSubring Ω))
    (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤)

include heC hj hproj hbase hfield hP hQ hgen in
/-- The retained image of the actual original decomposition group is the
arithmetic normalizer of the corresponding geometric metabelian inertia.
The field-source and local-ring squares use one chosen geometric prime. -/
theorem actual_closedCusp_metabelianDecomposition_eq_normalizer_of_alignedComparison
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) (ell : ℕ) [Fact ell.Prime]
    (jgeom : Spec (.of L) ⟶ pullback (specMap k κ) (i ≫ c))
    (jarith : Spec (.of F) ⟶ U)
    (x₀ : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase)
    (hx₀ : M.pointEquivPlace x₀ = v.val)
    (r₀ : v.val.toValuationSubring →ₐ[κ] κ)
    (hr₀ : RingHom.ker r₀.toRingHom = IsLocalRing.maximalIdeal v.val.toValuationSubring) :
    let Y := pullback (specMap k κ) (i ≫ c)
    let xi := Y.genericExtensionMorphism Ω
    let u := pullback.snd (specMap k κ) (i ≫ c)
    let x := x₀.val
    let fC := eC.hom ≫ pullback.fst c (specMap k κ)
    ∀ (α : A →+* C.presheaf.stalk (fC (x (IsLocalRing.closedPoint κ))))
      (β : v.val.toValuationSubring →+* M.C.presheaf.stalk (x (IsLocalRing.closedPoint κ)))
      (_hr : ∀ b : v.val.toValuationSubring, r₀ b = (Scheme.stalkClosedPointTo x).hom (β b))
      (_hcoef : ∀ a : A, β (algebraMap B v.val.toValuationSubring (algebraMap A B a)) =
        (fC.stalkMap (x (IsLocalRing.closedPoint κ))).hom (α a))
      (_hconst : xi ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
      (hactual : (xi ≫ u) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
        ((nonempty_fiber_iso ((xi ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm)
      (hchart : xi ≫ 𝟙 Y = ξ L Ω ≫ jgeom)
      (hpoint : (ξ L Ω ≫ jgeom) ≫ u = ξ F Ω ≫ jarith),
    let hchartPoint : xi ≫ u = ξ F Ω ≫ jarith :=
      (congrArg (fun t => t ≫ u) ((Category.comp_id xi).symm.trans hchart)).trans hpoint
    let t := pointedFundamentalGroupHom (𝟙 U) (ξ F Ω ≫ jarith) (xi ≫ u)
      ((Category.comp_id (ξ F Ω ≫ jarith)).trans hchartPoint.symm)
    let q := arithmeticFundamentalGroupHom k κ (i ≫ c) (xi ≫ u)
    let r := arithmeticProPMetabelianProjection ell q
    let μ := proPMetabelianMk ell (Aut (fiber xi))
    let E := geometricProPMetabelianKernelEquiv k κ U (i ≫ c) xi ell
    let ι := r.toMonoidHom.ker.subtype.comp E.toMonoidHom
    let ρ := (arithmeticProPMetabelianMk ell q).toMonoidHom.comp t.toMonoidHom
    let d := ρ.comp (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom
    let I := (genericPlaceInertia Y v.val (Q v)).map μ.toMonoidHom
    (d.comp (normalizationDecompositionInclusion A F Ω Qa)).range =
      Subgroup.normalizer (I.map ι).carrier := by
  intro Y xi u x fC α β hr hcoef hconst hactual halign hchart hpoint hchartPoint
    t q r μ E ι ρ d I
  let i₀ := pointedFundamentalGroupHom u xi (ξ F Ω ≫ jarith) hchartPoint
  let ρ₀ := arithmeticProPMetabelianMk ell q
  let J : Subgroup (Aut (fiber xi)) := genericPlaceInertia Y v.val (Q v)
  have hpointed : t.toMonoidHom.comp i₀.toMonoidHom = (fundamentalGroupHom u xi).toMonoidHom :=
    pointed_chart_then_actual u xi (ξ F Ω ≫ jarith) hchartPoint
  have hι : Function.Injective ι := Subtype.val_injective.comp E.injective
  have hker : ι.range = r.toMonoidHom.ker := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact (E a).property
    · intro hz
      exact ⟨E.symm ⟨z, hz⟩, congrArg Subtype.val (E.apply_symm_apply ⟨z, hz⟩)⟩
  have hsurj : Function.Surjective (algebraMap L Y.functionField) := by
    rw [hfield]
    exact (j.functionFieldMap_bijective_of_isOpenImmersion).2.comp M.ffEquiv.surjective
  have hI : J.map i₀.toMonoidHom =
      (Qa.inertia Gal(Ω/F)).map (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom := by
    change (genericPlaceInertia Y v.val (Q v)).map i₀.toMonoidHom = _
    rw [hQ]
    exact closedCusp_original_place_inertia_image
      k A B F κ L Ω v.val P Qa hP hgen hsurj u jgeom jarith hchart hpoint
  have hdiagram : ι.comp μ.toMonoidHom =
      ρ₀.toMonoidHom.comp (fundamentalGroupHom u xi).toMonoidHom := by
    apply MonoidHom.ext
    intro z
    exact geometricProPMetabelianKernelEquiv_apply_mk k κ U (i ≫ c) xi ell z
  have hI' : I.map ι = (Qa.inertia Gal(Ω/F)).map d := by
    change (J.map μ.toMonoidHom).map ι = _
    calc
      (J.map μ.toMonoidHom).map ι = J.map (ι.comp μ.toMonoidHom) :=
        Subgroup.map_map J ι μ.toMonoidHom
      _ = J.map (ρ.comp i₀.toMonoidHom) :=
        congrArg (fun m => J.map m)
          (hdiagram.trans (congrArg (fun m => ρ₀.toMonoidHom.comp m) hpointed.symm))
      _ = (J.map i₀.toMonoidHom).map ρ := (Subgroup.map_map J ρ i₀.toMonoidHom).symm
      _ = ((Qa.inertia Gal(Ω/F)).map
          (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom).map ρ :=
        congrArg (fun K => K.map ρ) hI
      _ = (Qa.inertia Gal(Ω/F)).map d :=
        Subgroup.map_map (Qa.inertia Gal(Ω/F)) ρ
          (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom
  let G := Aut (fiber xi)
  let Pgeo := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
  let π : G →ₜ* Pgeo :=
    ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  have : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
  have : Nontrivial (M.openBoundaryPlaces j) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  have hnorm :
      Subgroup.normalizer (I : Set (MaxSolvQuot Pgeo 2)) = I := by
    have h := curve_metabelian_boundaryInertia_self_normalizing M j hj hfield
      v w hw.symm (Q v) ell Pgeo π hπ
    change Subgroup.normalizer (J.map μ.toMonoidHom : Set (MaxSolvQuot Pgeo 2)) =
      J.map μ.toMonoidHom
    rw [show J.map μ.toMonoidHom = (J.map π.toMonoidHom).map (toMaxSolvQuot Pgeo 2) from
      (Subgroup.map_map J (toMaxSolvQuot Pgeo 2) π.toMonoidHom).symm]
    exact h
  have hbaseF : (ξ F Ω ≫ jarith) ≫ (i ≫ c) = ξ k Ω :=
    (congrArg (fun z => z ≫ (i ≫ c)) hchartPoint.symm).trans hactual
  obtain ⟨hl, ha⟩ := closedCusp_aligned_chart_point_data k κ Ω (i ≫ c)
    (ξ F Ω ≫ jarith) (xi ≫ u) hchartPoint.symm hactual halign
  have hq : r.toMonoidHom.comp ρ = (arithmeticFundamentalGroupHom k κ (i ≫ c)
        (ξ F Ω ≫ jarith)).toMonoidHom := by
    change r.toMonoidHom.comp (ρ₀.toMonoidHom.comp t.toMonoidHom) = _
    rw [← MonoidHom.comp_assoc]
    exact hl
  have hcrit := closedCusp_arithmetic_quotient_decomposition_eq_normalizer_iff_of_alignedComparison
    k A F κ Ω Qa (i ≫ c) jarith hbaseF ha ρ r.toMonoidHom hq ι hι hker I hnorm hI'
  change (d.comp (normalizationDecompositionInclusion A F Ω Qa)).range =
    Subgroup.normalizer (I.map ι).carrier
  rw [hI']
  apply hcrit.mpr
  intro γ hγ
  have hγ' : γ ∈ Subgroup.normalizer (I.map ι).carrier := by
    rw [hI']
    exact hγ
  obtain ⟨θ, g, hθproj, hθbase, _, hgpoint, hg⟩ :=
    metabelian_boundary_inertia_normalizer_label_fixes_of_alignedComparison
      k κ c i M eC heC j hj hproj hbase hfield Q hthree ell hconst hactual halign v γ hγ'
  have hθC : θ.hom ≫ fC = fC := hθproj
  have hx₀' : M.pointEquivPlace.symm v.val = x₀ :=
    M.pointEquivPlace.injective ((M.pointEquivPlace.apply_symm_apply v.val).trans hx₀.symm)
  have hx : x ≫ θ.hom = Spec.map (CommRingCat.ofHom (r γ).toRingHom) ≫ x := by
    have hfix := (M.pointEquivPlace_symm_semilinear_fixed_iff
      θ (r γ).toRingEquiv g hθbase hgpoint v.val).mpr hg
    change (M.pointEquivPlace.symm v.val).val ≫ θ.hom =
      Spec.map (CommRingCat.ofHom (r γ).toRingHom) ≫ (M.pointEquivPlace.symm v.val).val at hfix
    rw [hx₀'] at hfix
    exact hfix
  have hcontraction : (Q v).comap
      (normalizationIntegralLocalizedBaseRingMap A B v.val.toValuationSubring Ω) = Qa := by
    rw [hQ]
    exact (normalizationIntegralLocalizedBase_prime_data A B v.val.toValuationSubring Ω L P Qa hP).2
  exact closedCuspResidueMap_fixed_of_geometricPoint k A B v.val.toValuationSubring κ Ω
    Qa (Q v) hcontraction r₀ hr₀ fC x α β hr hcoef θ (r γ).toRingEquiv hθC hx

end AnabelianGeometry.WeightFiltration
