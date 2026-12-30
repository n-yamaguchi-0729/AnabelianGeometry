module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PointedFiniteStageBoundaryCyclicity
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaPointedChart

/-! # The actual finite-place chart and original inertia images at a pointed stage -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration
open scoped IsMulCommutative

namespace EtaleFundamentalGroups.Tame

variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "bκ" => Spec.algebraMap k κ
local notation "Xg" => (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "jg" => coefficientModelMap bκ c j
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "S" => CurveModel.openBoundaryPlaces M jg

variable [IsNormalIntegral (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  [IsLocallyNoetherian (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  [Algebra (pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  [IsSepClosure (pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  [∀ s : (originalGeometricOpenPairModel k κ c j).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c j), Algebra s.val.toValuationSubring Ω]
  [∀ s : (originalGeometricOpenPairModel k κ c j).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c j), IsScalarTower s.val.toValuationSubring
    (pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  (Q : ∀ s : (originalGeometricOpenPairModel k κ c j).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c j),
    Ideal (integralClosure s.val.toValuationSubring Ω))
  [∀ s, (Q s).IsMaximal]
  (x : Spec (.of Ω) ⟶ X)
  (U : OpenSubgroup π₁ᵉᵗ(x)) (B : PointedFiniteStageCover k κ E (j ≫ c) x U)

local notation "p" => finiteStageGeometricCoverMap k κ E (j ≫ c) (B.cover)
local notation "Y" => FiniteEtale.mk p
local notation "y" => Scheme.genericExtensionMorphism Xg Ω

/-- The actual top cover has cyclic boundary stabilizers represented by the
same fixed local normalization primes as in the original curve. -/
theorem exists_pointedFiniteStageLiteralBoundaryChart
    (hY : IsGalois Y) (z : Spec (.of Ω) ⟶ (Y).left) (hz : z ≫ (Y).hom = y)
    (_htame : (tameProjection c j x).toMonoidHom.ker ≤ U.toSubgroup)
    {A D : Type*} [Group A] [Group D] [IsMulCommutative D]
    (a : π₁ᵉᵗ(y) →* A) (q : A →* D) :
    let : IsGalois Y := hY
    let : IsIntegral (Y).left := isIntegral_left_of_isConnected_finiteEtale Y
    let F := Scheme.functionField Xg
    let L := (Y).left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y hY
    let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
    let : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq' rfl
    let t := (fiberObjEquivHom y Y).symm (Over.homMk z hz)
    ∀ (e : D ≃* Gal(L/F)),
      (∀ g : π₁ᵉᵗ(y),
        e (q (a g)) = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom y Y hY t g) →
      (∀ s : Place.galoisPlacePreimage (L := L) S, IsCyclic (MulAction.stabilizer Gal(L/F) s)) ∧
      Set.range (fun s : S =>
        (((genericPlaceInertia Xg s.val (Q s)).map a).map q).map e.toMonoidHom) =
        Set.range (MulAction.stabilizer Gal(L/F) : Place.galoisPlacePreimage (L := L) S → _) := by
  intro hGal hInt F L algFL dimFL galFL algKL tw t e hDeck
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let : IsCurveOver κ F :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      (M).toBase (M).ffEquiv (M).ffEquiv_algebraMap
  have hAb : IsMulCommutative Gal(L/F) := IsMulCommutative.of_comm (fun g h =>
    e.symm.injective ((map_mul e.symm g h).trans
      ((mul_comm (e.symm g) (e.symm h)).trans (map_mul e.symm h g).symm)))
  refine ⟨pointedFiniteStageBoundary_isCyclic E c j x U B hY _htame, ?_⟩
  exact Inertia.range_pointedBoundaryPlaceChart_inertia (X := Xg) Y hY S Ω Q t
    e hAb a q hDeck

end EtaleFundamentalGroups.Tame
