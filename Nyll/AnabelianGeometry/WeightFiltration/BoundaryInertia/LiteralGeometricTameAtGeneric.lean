/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GeometricBoundaryWildKernel
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspConstantAmbientClosure
public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspConstantFieldCharts
public import Nyll.AnabelianGeometry.CuspidalInertia.ConstantCompositumSeparableClosure
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.GeometricTameKernelComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FunctionFieldChartProperties
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.Tame.SuppliedGenericFieldWildKernel
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The actual geometric kernel of tame restriction -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory NeronModelInfra EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField

namespace AnabelianGeometry.WeightFiltration
/-- The tame group on the actual geometric open is the geometric kernel
of the tame arithmetic group, including the geometric primary part at the residue prime. -/
theorem existsUnique_literalGeometricTameArithmeticKernelEquiv
    (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (i : U ⟶ C) [IsOpenImmersion i]
    (r : ℕ) [Fact r.Prime] [CharP k r]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsSepClosure (pullback (specMap k κ) (i ≫ c) : Scheme).functionField Ω]
    [IsIntegral (pullback (specMap k κ) (i ≫ c) : Scheme)] :
    let β := specMap k κ
    let Z := pullback c β
    let Y := pullback β (i ≫ c)
    let d := pullback.snd c β
    let J := coefficientModelMap β c i
    let j := J ≫ (pullbackSymmetry β c).hom
    let _ : IsOpenImmersion J := originalGeometricOpen_isOpenImmersion k κ c i
    let _ : IsOpenImmersion j := inferInstanceAs
      (IsOpenImmersion (J ≫ (pullbackSymmetry β c).hom))
    let _ : IsIntegral Z := isIntegral_pullback_Spec_field β
    let x := (Y : Scheme).genericExtensionMorphism Ω
    let u := pullback.snd β (i ≫ c)
    ∃! E : π₁ᵗ(d, j, x) ≃ₜ* (tameArithmeticProjection k κ c i (x ≫ u)).ker,
      ∀ g, (E (tameProjection d j x g)).val =
        tameProjection c i (x ≫ u) (fundamentalGroupHom u x g) := by
  intro β Z Y d J j hJ hjOpen hZ x u
  let a : Z ⟶ C := pullback.fst c β
  let : IsProper d := inferInstanceAs (IsProper (pullback.snd c β))
  let : SmoothOfRelativeDimension 1 d :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c β))
  let : Smooth (i ≫ c) := inferInstance
  let : Smooth (j ≫ d) := inferInstance
  let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (i ≫ c)
  let : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral (j ≫ d)
  let F := C.functionField
  let L := (Z : Scheme).functionField
  let : Algebra κ L := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve d
  let : IsOpenImmersion (show Y ⟶ M.C from j) := hjOpen
  let : CharP κ r := charP_of_injective_ringHom (algebraMap k κ).injective r
  let g := j.functionFieldRingEquivOfIsOpenImmersion
  let f := i.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra L (Y : Scheme).functionField := g.toRingHom.toAlgebra
  let : Algebra F U.functionField := f.toRingHom.toAlgebra
  let : Algebra L Ω := ((algebraMap (Y : Scheme).functionField Ω).comp g.toRingHom).toAlgebra
  let : IsScalarTower L (Y : Scheme).functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hG : (algebraMap L Ω).comp g.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap (Y : Scheme).functionField Ω) := by
    apply RingHom.ext
    intro t
    exact congrArg (algebraMap (Y : Scheme).functionField Ω) (g.apply_symm_apply t)
  let : Algebra.IsSeparable L Ω :=
    Algebra.IsSeparable.of_equiv_equiv g.symm (RingEquiv.refl Ω) hG
  let : IsSepClosure L Ω := ⟨inferInstance, inferInstance⟩
  let : Algebra k F := (baseToFunctionField c).toAlgebra
  let : Algebra F L := (M.constantBaseEmbedding c (Iso.refl Z)).toAlgebra
  let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsSepClosure F Ω := M.isSepClosure_constantBaseEmbedding c (Iso.refl Z)
    (Category.id_comp d) Ω
  let : Algebra U.functionField Ω := ((algebraMap F Ω).comp f.symm.toRingHom).toAlgebra
  let : IsScalarTower F U.functionField Ω := IsScalarTower.of_algebraMap_eq fun t =>
    congrArg (algebraMap F Ω) (f.symm_apply_apply t).symm
  have hA : (algebraMap U.functionField Ω).comp f.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap F Ω) :=
    (IsScalarTower.algebraMap_eq F U.functionField Ω).symm
  let : Algebra.IsSeparable U.functionField Ω :=
    Algebra.IsSeparable.of_equiv_equiv f (RingEquiv.refl Ω) hA
  let : IsSepClosure U.functionField Ω := ⟨inferInstance, inferInstance⟩
  let : Algebra κ Ω := ((algebraMap L Ω).comp (algebraMap κ L)).toAlgebra
  let : IsScalarTower κ L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k Ω := ((algebraMap κ Ω).comp (algebraMap k κ)).toAlgebra
  let : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k F Ω := M.constantBaseEmbedding_ambient_scalarTower c (Iso.refl Z)
    (Category.id_comp d) Ω
  let pg := (Y : Scheme).functionFieldChartPoint g
  let pa := U.functionFieldChartPoint f
  obtain ⟨hdg, hpg, hqg⟩ :=
    Scheme.functionFieldChartPoint_isDominant_isPreimmersion_quasiCompact (Y : Scheme) g
  obtain ⟨hda, hpa, hqa⟩ :=
    Scheme.functionFieldChartPoint_isDominant_isPreimmersion_quasiCompact U f
  let : IsDominant pg := hdg
  let : IsDominant pa := hda
  let : IsPreimmersion pg := hpg
  let : IsPreimmersion pa := hpa
  let : QuasiCompact pg := hqg
  let : QuasiCompact pa := hqa
  have hGChart : Spec.map (CommRingCat.ofHom (algebraMap L (Y : Scheme).functionField)) ≫ pg =
      (Y : Scheme).fromSpecStalk (genericPoint (Y : Scheme)) :=
    Scheme.functionFieldChartPoint_cancel Y g
  have hAChart : Spec.map (CommRingCat.ofHom (algebraMap F U.functionField)) ≫ pa =
      U.fromSpecStalk (genericPoint U) := Scheme.functionFieldChartPoint_cancel U f
  have hg : pg ≫ j = (Z : Scheme).fromSpecStalk (genericPoint (Z : Scheme)) :=
    (Scheme.functionFieldChartPoint_comp_openImmersion (RingEquiv.refl L) j).trans
      (Scheme.functionFieldChartPoint_refl Z)
  have ha : pa ≫ i = C.fromSpecStalk (genericPoint C) :=
    (Scheme.functionFieldChartPoint_comp_openImmersion (RingEquiv.refl F) i).trans
      (Scheme.functionFieldChartPoint_refl C)
  have hproj : j ≫ (Iso.refl Z).hom ≫ a = u ≫ i := by
    change (J ≫ (pullbackSymmetry β c).hom) ≫ 𝟙 Z ≫ pullback.fst c β =
      (pullback.snd β (i ≫ c)) ≫ i
    rw [Category.id_comp, Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact originalGeometricOpen_projection k κ c i
  have hRange : Set.range (⇑j : ↥Y → ↥Z) = (⇑a) ⁻¹' Set.range i := by
    let e := (pullbackSymmetry β c).hom
    have he : e ≫ a = pullback.snd β c := pullbackSymmetry_hom_comp_fst β c
    have h := range_originalGeometricOpen k κ c i
    rw [show Set.range (⇑j : ↥Y → ↥Z) = e '' Set.range J from
      Set.range_comp e J, h]
    apply Set.ext
    intro z
    constructor
    · rintro ⟨t, ht, rfl⟩
      change (e ≫ a) t ∈ Set.range i
      rw [he]
      exact ht
    · intro hz
      obtain ⟨t, rfl⟩ := e.homeomorph.surjective z
      refine ⟨t, ?_, rfl⟩
      change (e ≫ a) t ∈ Set.range i at hz
      rw [he] at hz
      exact hz
  have hpoint : (ξ L Ω ≫ pg) ≫ u = ξ F Ω ≫ pa :=
    (M.constantBaseEmbedding_openChart_ambient c (Iso.refl Z) i j u hproj
      (Category.id_comp d) Ω).1
  have hx : x = ξ L Ω ≫ pg :=
    (Category.comp_id x).symm.trans (Scheme.functionFieldChartPoint_hchartpoint Y g)
  have hc : x ≫ 𝟙 Y = ξ L Ω ≫ pg := (Category.comp_id x).trans hx
  have hL := boundaryWildKernel_map_constantBaseChange k κ c i j Ω r hRange
    pg pa hg ha j.denseRange_of_isOpenImmersion rfl hc hpoint rfl (fun _ => rfl) rfl
  have hGker := tameProjection_ker_of_supplied_generic_field (Ω := Ω)
    d j r pg hGChart g.surjective
  have hAker := tameProjection_ker_of_supplied_generic_field (Ω := Ω)
    c i r pa hAChart f.surjective
  have he := existsUnique_geometricTameKernelEquiv_of_map_ker k κ c i d j
    (ξ L Ω ≫ pg) (ξ F Ω ≫ pa) hpoint
    ((congrArg (Subgroup.map (pointedFundamentalGroupHom u _ _ hpoint).toMonoidHom)
      hGker).trans (hL.trans hAker.symm))
  -- Only the marked points are transported, after comparing the actual kernels.
  have hEq (x' : Spec (.of Ω) ⟶ Y) (y' : Spec (.of Ω) ⟶ U)
      (h₁ : x' = x) (h₂ : x' ≫ u = y')
      (H : ∃! E : π₁ᵗ(d, j, x') ≃ₜ* (tameArithmeticProjection k κ c i y').ker,
        ∀ g, (E (tameProjection d j x' g)).val =
          tameProjection c i y' (pointedFundamentalGroupHom u x' y' h₂ g)) :
      ∃! E : π₁ᵗ(d, j, x) ≃ₜ* (tameArithmeticProjection k κ c i (x ≫ u)).ker,
        ∀ g, (E (tameProjection d j x g)).val =
          tameProjection c i (x ≫ u) (fundamentalGroupHom u x g) := by
    subst x'
    subst y'
    exact H
  exact hEq _ _ hx.symm hpoint he

end AnabelianGeometry.WeightFiltration
