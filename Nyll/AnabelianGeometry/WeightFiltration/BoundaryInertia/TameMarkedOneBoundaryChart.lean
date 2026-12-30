module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PointedFiniteStageLiteralBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryRange
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCover

/-! # Original inertia images for one marked finite cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.FiniteField EtaleFundamentalGroups.Inertia
open SchemeTheory ProCGroups ProCGroups.ProC
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

section BoundaryRangeConversion

local instance integralCoverGalois {X : Scheme} [IsIntegral X] :
    GaloisCategory (FiniteEtale X) := by
  infer_instance

attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

/-- Compare the original stabilizers in the same chart used for the
intermediate boundary count. -/
theorem pointedBoundaryChart_stabilizer_range
    {κ : Type} [Field κ] {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X] [Algebra κ X.functionField]
    (Y : FiniteEtale X) (hY : IsGalois Y) (S : Set (Place κ X.functionField))
    {D G : Type*} [Group D] [Group G] {B : Type} (I : B → Subgroup G) (q : G →* D) :
    letI : IsGalois Y := hY
    letI : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
    let F := X.functionField
    let L := Y.left.functionField
    letI hL : Field L := inferInstanceAs (Field Y.left.functionField)
    letI : AddCommGroup L := hL.toAddCommGroup
    letI : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
    letI : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
    letI : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y hY
    letI : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    letI : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (d : D ≃* Gal(L/F)) (hfin : Finite (Place.galoisPlacePreimage (L := L) S))
      (hcyc : ∀ v : Place.galoisPlacePreimage (L := L) S,
        IsCyclic (MulAction.stabilizer Gal(L/F) v)),
      let C := pointedGaloisCoverBoundaryPlaceChart Y hY S d hfin hcyc
      Set.range (fun b => ((I b).map q).map d.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(L/F) : Place.galoisPlacePreimage (L := L) S → _) →
      Set.range (fun b => ((I b).map q).map C.deck.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(C.L/C.F) : C.UpperBoundary → _) := by
  intros
  rename_i C h
  dsimp (config := { instances := true }) only
    [C, FiniteBoundaryPlaceChart.UpperBoundary, pointedGaloisCoverBoundaryPlaceChart, inferInstance]
  exact h

end BoundaryRangeConversion

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  (E : IntermediateField k κ) [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]
  [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  (Ω : Type) [Field Ω] [IsSepClosed Ω]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  [∀ s : OriginalGeometricBoundaryPlace k κ c j, Algebra s.val.toValuationSubring Ω]
  [∀ s : OriginalGeometricBoundaryPlace k κ c j, IsScalarTower s.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  (Q : ∀ s : OriginalGeometricBoundaryPlace k κ c j,
    Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω))
  [∀ s, (Q s).IsMaximal] (sigma sigma' : Set ℕ)

local notation "b" => Spec.algebraMap k κ
local notation "Xg" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "y" => Scheme.genericExtensionMorphism Xg Ω
local notation "x" => y ≫ Limits.pullback.snd b (j ≫ c)
local notation "π" => tameArithmeticProjection k κ c j x
local notation "S" => CurveModel.openBoundaryPlaces (originalGeometricOpenPairModel k κ c j)
  (coefficientModelMap b c j)

variable (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
    (tameArithmeticProjection k κ c j
      (Scheme.genericExtensionMorphism (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)) Ω ≫
        Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)))))

local notation "N" => TwoPrimeSet.abelianFirstTopEtaleArithmetic sigma sigma' π U
  (tameProjection c j x)
local notation "G" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (TwoPrimeSet.arithmeticAbelianProjection sigma sigma' π))
local notation "Deck" => TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π U
local notation "a" => ContinuousMonoidHom.comp (TwoPrimeSet.abelianFirstGeometricMap sigma sigma' π)
  (geometricTameArithmeticProjection k κ c j y)

-- The finite deck chart retains the literal base and upper function field instances.
/-- Boundary stabilizers of the original cover are cyclic and are exactly the images of the
original geometric inertia family under the marked finite deck projection. -/
theorem tameMarked_finiteBoundaryStabilizers
    (B : PointedFiniteStageCover k κ E (j ≫ c) x (N).toOpenSubgroup) :
    let Y := FiniteEtale.mk (finiteStageGeometricCoverMap k κ E (j ≫ c) B.cover)
    ∀ (hY : IsGalois Y) (z : Spec (.of Ω) ⟶ Y.left) (hz : z ≫ Y.hom = y)
      (q : G →* Deck),
      let : IsGalois Y := hY
      let : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
      let F := (Xg).functionField
      let L := Y.left.functionField
      let : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
      let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
      let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y hY
      let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
      let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
      ∀ (d : Deck ≃* Gal(L/F))
        (_hd : ∀ g, d (q ((a) g)) =
          finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (X := Xg) y Y hY
            ((fiberObjEquivHom y Y).symm (Over.homMk z hz)) g),
        (∀ s : Place.galoisPlacePreimage (L := L) S, IsCyclic (MulAction.stabilizer Gal(L/F) s)) ∧
        Set.range (fun s => (((intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s :
          Subgroup G).map q).map d.toMonoidHom)) =
          Set.range (MulAction.stabilizer Gal(L/F) : Place.galoisPlacePreimage (L := L) S → _) := by
  intro Y hY z hz q gal int F L alg dim fgalois base tower d hd
  let Q' : ∀ s : S, Ideal (integralClosure s.val.toValuationSubring Ω) := fun s => Q s
  let hmax : ∀ s : OriginalGeometricBoundaryPlace k κ c j, (Q s).IsMaximal := inferInstance
  let : ∀ s, (Q' s).IsMaximal := fun s => hmax s
  let : IsMulCommutative Deck := TwoPrimeSet.abelianFirstOpenDeck_isMulCommutative sigma sigma' π U
  have ht : (tameProjection c j x).toMonoidHom.ker ≤ ((N) : Subgroup _) := by
    intro g hg
    change tameProjection c j x g ∈ TwoPrimeSet.abelianFirstTopCoverOriginal sigma sigma' π U
    rw [show tameProjection c j x g = 1 from hg]
    exact Subgroup.one_mem _
  have hs := exists_pointedFiniteStageLiteralBoundaryChart (κ := κ) (X := X) (Ω := Ω)
    E c j Q' x (N).toOpenSubgroup B hY z hz ht (A := G) (D := Deck) (a).toMonoidHom q d hd
  have hr := range_intrinsicGeometricBoundaryInertia_map k κ c j Ω Q sigma sigma' q d.toMonoidHom
  exact ⟨hs.1, hr.trans hs.2⟩

section NativeBoundaryChartData

attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

/-- The two kinds of boundary data for the same literal marked finite chart. -/
theorem tameMarked_finiteStageBoundaryChart_data
    (B : PointedFiniteStageCover k κ E (j ≫ c) x (N).toOpenSubgroup) :
    let Y := FiniteEtale.mk (finiteStageGeometricCoverMap k κ E (j ≫ c) B.cover)
    ∀ (hY : IsGalois Y) (z : Spec (.of Ω) ⟶ Y.left) (hz : z ≫ Y.hom = y)
      (q : G →* Deck),
      let : IsGalois Y := hY
      let : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
      let F := (Xg).functionField
      let L := Y.left.functionField
      let : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
      let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
      let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y hY
      let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
      let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
      ∀ (d : Deck ≃* Gal(L/F))
        (_hd : ∀ g, d (q ((a) g)) =
          finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (X := Xg) y Y hY
            ((fiberObjEquivHom y Y).symm (Over.homMk z hz)) g),
        ∃ (hc : ∀ v : Place.galoisPlacePreimage (L := L) S,
            IsCyclic (MulAction.stabilizer Gal(L/F) v)),
          ∀ (hf : Finite (Place.galoisPlacePreimage (L := L) S)),
            let chart := pointedGaloisCoverBoundaryPlaceChart Y hY S d hf hc
            Set.range (fun s => (((intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s :
              Subgroup G).map q).map chart.deck.toMonoidHom)) =
              Set.range (MulAction.stabilizer Gal(chart.L/chart.F) : chart.UpperBoundary → _) := by
  intro Y hY z hz q gal int F L alg dim galois coeff tower d hd
  have native := tameMarked_finiteBoundaryStabilizers k κ E c j Ω Q sigma sigma' U B hY z hz q d hd
  refine ⟨native.1, ?_⟩
  intro hf chart
  let inertia (s : GeometricBoundaryPoint k κ c j) :=
    (intrinsicGeometricBoundaryInertia k κ c j Ω Q sigma sigma' s).toSubgroup
  have transfer := pointedBoundaryChart_stabilizer_range Y hY S inertia q
  have atDeck := transfer d hf native.1
  exact atDeck native.2

end NativeBoundaryChartData

end EtaleFundamentalGroups.Tame
