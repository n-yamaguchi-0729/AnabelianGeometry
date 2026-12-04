/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspLiftRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AlgebraicCurves.Models.Ramification.BoundaryNormalizationPrimes

/-! # Cuspidal recognition on an original open curve -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.FiniteField

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

private theorem originalMetabelian_alignment_of_eq
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsSepClosed κ] [IsSepClosed Ω] {X : Scheme}
    (f : X ⟶ Spec (.of k)) (x y : Spec (.of Ω) ⟶ X) (h : y = x)
    (hx : x ≫ f = ξ k Ω) (hy : y ≫ f = ξ k Ω)
    (ha : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) :
    fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hy)).symm =
      ((nonempty_fiber_iso (y ≫ f) (ξ k κ)).some).symm := by
  subst y
  exact ha

local instance originalMetabelian_compactKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : X ⟶ C) [IsOpenImmersion i]

local notation "b" => Spec.algebraMap k κ
local notation "curveMap" => i ≫ c
local notation "Y" => (pullback (Spec.algebraMap k κ) (i ≫ c) : Scheme)
local notation "F" => Scheme.functionField Y
local notation "PointField" => SeparableClosure (Scheme.functionField X)
local notation "marking" => tameGenericMarking k κ curveMap
local notation "M" => originalGeometricOpenPairModel k κ c i
local notation "cbar" => pullback.fst b c
local notation "j" => coefficientModelMap b c i
local notation "B" => GeometricBoundaryPoint k κ c i
local notation "E" => originalGeometricBoundaryEquiv k κ c i
local notation "hj" => Scheme.Hom.denseRange_of_isOpenImmersion j

local instance originalMetabelian_openImmersion : IsOpenImmersion j :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from IsOpenImmersion))
    (coefficientBaseChange_isPullback b c i).flip (inferInstance : IsOpenImmersion i)

local instance originalMetabelian_fieldAlgebra : Algebra F PointField := (marking).fieldAlgebra

local instance originalMetabelian_geometricClosure : IsSepClosure F PointField :=
  (marking).geometricClosure

local notation "Q" => CurveModel.boundaryNormalizationPrimes (Ω := PointField) M j

local instance originalMetabelian_primeMaximal (s : (M).openBoundaryPlaces j) :
    (Q s).IsMaximal :=
  CurveModel.boundaryNormalizationPrimes_isMaximal M j s

local notation "y" => Scheme.genericExtensionMorphism Y PointField
local notation "u" => pullback.snd b curveMap
local notation "x" => y ≫ u
local notation "q" => arithmeticFundamentalGroupHom k κ curveMap x

variable (p : ℕ) [Fact p.Prime]

local notation "r" => arithmeticProPMetabelianProjection p q
local notation "e" => geometricProPMetabelianKernelEquiv k κ X curveMap y p
local notation "Δ" => Aut (fiber y)
local notation "P" => Δ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ
local notation "Gₘ" => MaxSolvQuot P 2
local notation "hP" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) (proPMetabelian_hasPGroupOpenNormalBasis p Δ)
  (ContinuousMonoidHom.toContinuousMonoidHom e) (ContinuousMulEquiv.surjective e)

omit [CharZero k] [Field.FG k] [CharZero κ] [IsAlgClosed κ] [IsSepClosure k κ]
  [IsIntegral C] [CompactSpace X] [QuasiSeparatedSpace X] in
private theorem originalMetabelian_modelField :
    algebraMap F F = ((j).functionFieldMap hj).comp (M).ffEquiv.toRingHom := by
  ext a
  exact ((j).functionFieldRingEquivOfIsOpenImmersion.apply_symm_apply a).symm

local instance originalMetabelian_geometricTDS : TotallyDisconnectedSpace Gₘ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P 2) (topDerivedTop_isClosedInst (G := P) (m := 2))

local instance originalMetabelian_kernelTDS : TotallyDisconnectedSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.totallyDisconnectedSpace

local instance originalMetabelian_kernelCompact : CompactSpace (r).toMonoidHom.ker :=
  (e).toHomeomorph.compactSpace

/-- The inertia of an actual geometric boundary point in the original arithmetic
pro-p metabelian kernel, with its representative chosen in the normalization. -/
@[no_expose] def originalMetabelianCuspKernel (s : B) : ClosedSubgroup (r).toMonoidHom.ker := by
  let j₀ : Y ⟶ (M).C := j
  let : IsOpenImmersion j₀ := originalMetabelian_openImmersion k κ c i
  exact criterionCuspKernel k κ c i M j₀
    (Scheme.Hom.denseRange_of_isOpenImmersion j₀)
    (originalMetabelian_modelField k κ c i) Q p ((E) s)

/-- Proposition 5.4 for the original open curve with at least three geometric
cusps. The lift of the generic point and its normalization primes are constructed
from the curve. -/
theorem original_metabelian_cusp_iff_cyclotomic_and_normallyTerminal
    (hthree : 3 ≤ Nat.card B) (I : ClosedSubgroup (r).toMonoidHom.ker)
    (hgen : ∃ z : (r).toMonoidHom.ker, z ≠ 1 ∧
      (Subgroup.zpowers z).topologicalClosure = I.toSubgroup) :
    (∃ (s : B) (a : (r).toMonoidHom.ker),
      I.toSubgroup = (originalMetabelianCuspKernel k κ c i p s).toSubgroup.map
        (MulAut.conj a).toMonoidHom) ↔
      IsCyclotomicType p r hP I ∧ IsNormallyTerminal I.toSubgroup := by
  let T := originalGeometricOpenPairModelIso k κ c i
  have hT : T.hom ≫ pullback.snd c b = (M).toBase :=
    pullbackSymmetry_hom_comp_snd b c
  have hbase : j ≫ (M).toBase = pullback.fst b curveMap :=
    originalGeometricOpen_structure k κ c i
  have hproj : j ≫ T.hom ≫ pullback.fst c b = u ≫ i := by
    change j ≫ (pullbackSymmetry b c).hom ≫ pullback.fst c b = u ≫ i
    rw [pullbackSymmetry_hom_comp_fst]
    exact originalGeometricOpen_projection k κ c i
  have hthree' : 3 ≤ Nat.card ((M).openBoundaryPlaces j) := Nat.card_congr (E) ▸ hthree
  let : SmoothOfRelativeDimension 1 (j ≫ cbar) :=
    smoothOfRelativeDimension_comp (n := 0) (m := 1) (f := j) cbar
  let : Smooth (j ≫ cbar) := SmoothOfRelativeDimension.smooth 1 (j ≫ cbar)
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (j ≫ cbar)
  let : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  let : IsNormalIntegral Y := IsNormalIntegral.of_stalks Y
    (fun t => (Smooth.isDomain_and_isIntegrallyClosed_stalk (j ≫ cbar) t).2)
  let : CompactSpace Y := inferInstance
  let : IsNoetherian Y := ⟨⟩
  let : QuasiCompact j := inferInstance
  let : QuasiSeparated j := inferInstance
  let : IsCurveOver κ F := isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
    (j ≫ cbar) (RingEquiv.refl _) (fun _ => rfl)
  let : Algebra.EssFiniteType κ F := essFiniteType_functionField (j ≫ cbar)
  let : Algebra κ PointField := (marking).geometricAlgebra
  let : Algebra k PointField := (marking).baseAlgebra
  let : IsScalarTower k κ PointField := (marking).coefficientTower
  let : CharZero PointField := Algebra.charZero_of_charZero (R := k) (A := PointField)
  let : IsAlgClosed PointField := IsAlgClosure.isAlgClosed (R := F) (K := PointField)
  have hconst : y ≫ pullback.fst b curveMap = ξ κ PointField := (marking).overCoefficient
  have hcoef : y ≫ (j ≫ cbar) = ξ κ PointField :=
    (congrArg (fun z => y ≫ z) hbase).trans hconst
  let : IsScalarTower κ F PointField := genericExtensionMorphism_scalarTower_of_coefficient _ hcoef
  have hactual : x ≫ curveMap = ξ k PointField :=
    (congrArg (fun z => z ≫ curveMap) (marking).overOriginal).trans (marking).overBase
  have halign := originalMetabelian_alignment_of_eq k κ PointField curveMap
    (Scheme.genericExtensionMorphism X PointField) x (marking).overOriginal
    (marking).overBase hactual (marking).aligned
  let j₀ : Y ⟶ (M).C := j
  let : IsOpenImmersion j₀ := originalMetabelian_openImmersion k κ c i
  let : QuasiCompact j₀ := show QuasiCompact j from inferInstance
  let : QuasiSeparated j₀ := show QuasiSeparated j from inferInstance
  have hcriterion := metabelian_cuspKernel_iff_cyclotomic_and_normallyTerminal k κ c i
    M T hT j₀ (Scheme.Hom.denseRange_of_isOpenImmersion j₀)
    (originalMetabelian_modelField k κ c i) hproj hbase Q p
    hthree' hconst hactual halign I hgen
  refine Iff.trans ?_ hcriterion
  constructor
  · rintro ⟨s, a, hs⟩
    exact ⟨(E) s, a, by simpa only [originalMetabelianCuspKernel] using hs⟩
  · rintro ⟨s, a, hs⟩
    refine ⟨(E).symm s, a, ?_⟩
    simpa only [originalMetabelianCuspKernel, Equiv.apply_symm_apply] using hs

end AnabelianGeometry.WeightFiltration
