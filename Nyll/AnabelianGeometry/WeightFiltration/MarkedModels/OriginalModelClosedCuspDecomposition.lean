/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspAmbientContraction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspNativeMetabelianDecomposition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspConstantAmbientClosure
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveModelGeometricGenericLift

/-! # The closed-cusp decomposition with the original marked curve model -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia AnabelianGeometry.GeometricFundamentalGroup
open ProCGroups ProCGroups.ProC NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

local instance compactOriginalClosedCuspKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (f : A →ₜ* B) :
    CompactSpace f.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker f).isClosedEmbedding_subtypeVal.compactSpace

/-- A field chart carries the given algebraic closure along the same
geometric function-field embedding. -/
theorem modelFieldChart_isAlgClosure
    {F K Ω : Type} [Field F] [Field K] [Field Ω]
    (E : F ≃+* K) [Algebra K Ω] [IsAlgClosure K Ω] :
    let : Algebra F K := E.toRingHom.toAlgebra
    let : Algebra F Ω := ((algebraMap K Ω).comp E.toRingHom).toAlgebra
    IsAlgClosure F Ω := by
  intro aFK aFΩ
  have : IsScalarTower F K Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic F K :=
    (Algebra.isIntegral_of_surjective
      (show Function.Surjective (algebraMap F K) from E.surjective)).isAlgebraic
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F K Ω
  exact ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩

/-- An aligned original generic point identifies its actual geometric
coefficient embedding with the one through the curve-model field. -/
theorem modelFieldChart_coefficient_scalarTower
    {κ L Ω : Type} [Field κ] [Field L] [Field Ω] [Algebra κ L] [Algebra κ Ω]
    (M : CurveModel κ L) {Y : Scheme} [IsIntegral Y] (j : Y ⟶ M.C) (hj : DenseRange j)
    [Algebra L Y.functionField] [Algebra Y.functionField Ω] [Algebra L Ω]
    [IsScalarTower L Y.functionField Ω]
    (hfield : algebraMap L Y.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (b : Y ⟶ Spec (.of κ)) (hbase : j ≫ M.toBase = b)
    (hconst : Y.genericExtensionMorphism Ω ≫ b = ξ κ Ω) :
    IsScalarTower κ L Ω := by
  have hbaseMap (a : κ) : algebraMap L Y.functionField (algebraMap κ L a) =
      baseToFunctionField b a := by
    calc
      _ = j.functionFieldMap hj (M.ffEquiv (algebraMap κ L a)) := DFunLike.congr_fun hfield _
      _ = baseToFunctionField b a := by
        rw [M.ffEquiv_algebraMap, Scheme.Hom.functionFieldMap_baseToFunctionField, hbase]
  have hpointMap : Y.genericExtensionMorphism Ω ≫ b = Spec.map (CommRingCat.ofHom
      ((algebraMap Y.functionField Ω).comp (baseToFunctionField b))) := by
    change (Spec.map (CommRingCat.ofHom (algebraMap Y.functionField Ω)) ≫
      Y.fromSpecStalk (genericPoint Y)) ≫ b = _
    rw [Category.assoc, fromSpecStalk_generic_comp_toBase, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  have hΩMap : algebraMap κ Ω =
      (algebraMap Y.functionField Ω).comp (baseToFunctionField b) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective (hconst.symm.trans hpointMap))
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact (DFunLike.congr_fun hΩMap a).trans
    ((congrArg (algebraMap Y.functionField Ω) (hbaseMap a).symm).trans
      (IsScalarTower.algebraMap_apply L Y.functionField Ω (algebraMap κ L a)).symm)

variable
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C) [IsOpenImmersion i]
    [IsIntegral (pullback (specMap k κ) (i ≫ c))]
    [IsNormalIntegral (pullback (specMap k κ) (i ≫ c))]
    [IsLocallyNoetherian (pullback (specMap k κ) (i ≫ c))]
    [CompactSpace ↑(pullback (specMap k κ) (i ≫ c))]
    {L : Type} [Field L] [Algebra κ L] [IsCurveOver κ L]
    (M : CurveModel κ L)
    (eC : M.C ≅ pullback c (specMap k κ))
    (heC : eC.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (j : pullback (specMap k κ) (i ≫ c) ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) (i ≫ c))
    (Ω : Type) [Field Ω] [Algebra (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsAlgClosure (pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]

include hbase in
/-- The original marked arithmetic quotient identifies the decomposition
at the old closed cusp with the normalizer of the chosen geometric cusp
inertia, using the visible compactification and point. All field charts and
both closure structures are the ones obtained from the actual model. -/
theorem originalModel_closedCusp_metabelianDecomposition_eq_normalizer
    (hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j)) (ell : ℕ) [Fact ell.Prime]
    (x₀ : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase)
    (v : M.openBoundaryPlaces j) (hx₀ : M.pointEquivPlace x₀ = v.val) :
    let Y := pullback (specMap k κ) (i ≫ c)
    let u := pullback.snd (specMap k κ) (i ≫ c)
    let xi := Y.genericExtensionMorphism Ω
    let eL := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
    let : CharZero L := Algebra.charZero_of_charZero (R := κ) (A := L)
    let : Algebra L Y.functionField := eL.toRingHom.toAlgebra
    let : CharZero Y.functionField := Algebra.charZero_of_charZero (R := L)
      (A := Y.functionField)
    let : Algebra L Ω := ((algebraMap Y.functionField Ω).comp eL.toRingHom).toAlgebra
    let : IsScalarTower L Y.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure L Ω := modelFieldChart_isAlgClosure eL
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
    let F := C.functionField
    let : Algebra k F := (baseToFunctionField c).toAlgebra
    let : CharZero F := Algebra.charZero_of_charZero (R := k) (A := F)
    let : Algebra F L := (M.constantBaseEmbedding c eC).toAlgebra
    let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
    let : IsAlgClosure F Ω := M.isAlgClosure_constantBaseEmbedding c eC heC Ω
    let : ∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω :=
      fun p => ((algebraMap L Ω).comp (algebraMap p.val.toValuationSubring L)).toAlgebra
    let : ∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring L Ω :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω)) (_hQ : ∀ p, (Q p).IsMaximal)
      (_hconst : xi ≫ pullback.fst (specMap k κ) (i ≫ c) = ξ κ Ω)
      (hactual : (xi ≫ u) ≫ (i ≫ c) = ξ k Ω)
      (_halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
        ((nonempty_fiber_iso ((xi ≫ u) ≫ (i ≫ c)) (ξ k κ)).some).symm),
    let fC := eC.hom ≫ pullback.fst c (specMap k κ)
    let A := C.presheaf.stalk (fC (x₀.val (IsLocalRing.closedPoint κ)))
    let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    let : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
    let jgeom := Y.functionFieldChartPoint eL
    let jarith := U.functionFieldChartPoint
      ((RingEquiv.refl F).trans i.functionFieldRingEquivOfIsOpenImmersion)
    let hchart : xi ≫ 𝟙 Y = ξ L Ω ≫ jgeom := Scheme.functionFieldChartPoint_hchartpoint Y eL
    let hpoint : (ξ L Ω ≫ jgeom) ≫ u = ξ F Ω ≫ jarith :=
      (M.constantBaseEmbedding_openChart_ambient c eC i j u hproj heC Ω).1
    let hchartPoint : xi ≫ u = ξ F Ω ≫ jarith :=
      (congrArg (fun t => t ≫ u) ((Category.comp_id xi).symm.trans hchart)).trans hpoint
    let t := pointedFundamentalGroupHom (𝟙 U) (ξ F Ω ≫ jarith) (xi ≫ u)
      ((Category.comp_id (ξ F Ω ≫ jarith)).trans hchartPoint.symm)
    let q := arithmeticFundamentalGroupHom k κ (i ≫ c) (xi ≫ u)
    let r := arithmeticProPMetabelianProjection ell q
    let E := geometricProPMetabelianKernelEquiv k κ U (i ≫ c) xi ell
    let ι := r.toMonoidHom.ker.subtype.comp E.toMonoidHom
    let ρ := (arithmeticProPMetabelianMk ell q).toMonoidHom.comp t.toMonoidHom
    let d := ρ.comp (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom
    let μ := proPMetabelianMk ell (Aut (fiber xi))
    let I := (genericPlaceInertia Y v.val (Q v)).map μ.toMonoidHom
    ∃ Qa : Ideal (normalizationCommAlgCat A Ω), Qa.IsMaximal ∧
      NormalizationPrimeContractsAlongAmbient Qa (Q v) ∧
      (d.comp (normalizationDecompositionInclusion A F Ω Qa)).range =
        Subgroup.normalizer (I.map ι).carrier := by
  intro Y u xi eL hCL aLY hCY aLΩ tLYΩ hLOmega hΩ F aKF hCF aFL aFΩ hFOmega aVΩ tVLΩ
    Q hQ hconst hactual halign fC A aAΩ tAFΩ jgeom jarith hchart hpoint hchartPoint
    t q r E ι ρ d μ I
  let hj := j.denseRange_of_isOpenImmersion
  have hfield : algebraMap L Y.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom := rfl
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower κ L Ω :=
    modelFieldChart_coefficient_scalarTower M j hj hfield _ hbase hconst
  have : ∀ p : M.openBoundaryPlaces j, IsScalarTower κ p.val.toValuationSubring Ω :=
    fun p => IsScalarTower.to₁₂₄ κ p.val.toValuationSubring L Ω
  have : IsScalarTower k F Ω := M.constantBaseEmbedding_ambient_scalarTower c eC heC Ω
  have hx : M.pointEquivPlace x₀ ∈ M.openBoundaryPlaces j := hx₀.symm ▸ v.property
  let w : M.openBoundaryPlaces j := ⟨M.pointEquivPlace x₀, hx⟩
  have hw : w = v := Subtype.ext hx₀
  obtain ⟨Qa, hQa, hContraction, hD⟩ :=
    native_closedCusp_metabelianDecomposition_eq_normalizer k κ c i M eC heC
      j hj hproj hbase hfield Q rfl rfl hthree ell x₀ hx jgeom jarith
      hconst hactual halign hchart hpoint
  refine ⟨Qa, hQa, Eq.mp (congrArg (fun p => NormalizationPrimeContractsAlongAmbient Qa (Q p))
    hw) hContraction, ?_⟩
  exact hD.trans (congrArg (fun p : M.openBoundaryPlaces j =>
    Subgroup.normalizer (((genericPlaceInertia Y p.val (Q p)).map μ.toMonoidHom).map ι).carrier) hw)

end AnabelianGeometry.WeightFiltration
