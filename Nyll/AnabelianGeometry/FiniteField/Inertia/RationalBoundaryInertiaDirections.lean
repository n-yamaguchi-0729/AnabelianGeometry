/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricFrobeniusCosetPresentation
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalCompactificationPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.AffineNormalizationStalkDecomposition
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalBoundaryArtinImages
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparatingRationalPresentation

/-!
# The actual rational cusp directions are infinite and separate

The full inertia of the selected original normalization lift agrees with
the full inertia at its original compactification place. The native Artin
comparison then proves infinitude and finite intersections of distinct
rational cusp directions in the actual abelianized first quotient.

The required rational presentation of the open function field and its
principal-divisor theorem are constructed from the original smooth curve.
No function-field presentation, separation property, or matching of cusps
is supplied as an additional input.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve FunctionField
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

attribute [local instance] normalizationCommAlgGaloisAction
  AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
local notation "B" => TopologicalAbelianization P₁
local notation "RC" => NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c
local notation "RB" => RationalBoundaryPointOfOpen k c j

/-- The chosen original rational lift has exactly the original
place-normalization inertia image, in the same supplied first quotient. -/
theorem rationalFirstCoverAbelianInertia_eq_placeImage (P : RC) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let v := rationalCompactificationPlace c j P
    ∃ Q : Ideal (integralClosure v.toValuationSubring Ω), Q.IsMaximal ∧
      rationalFirstCoverAbelianInertia k κ Ω c j P =
        originalFirstPlaceInertiaImage U Ω π v Q := by
  intro baseAlgebra v
  let x : closedPoints C := ⟨P.val (IsLocalRing.closedPoint k),
    mem_closedPoints_iff.mpr (rationalPoint_center_isClosed k c P)⟩
  let A := C.presheaf.stalk x.val
  let : Algebra A U.functionField :=
    genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) x.val
  have : IsFractionRing A U.functionField :=
    genericFieldSourceStalk_isFractionRing (U.fromSpecStalk (genericPoint U) ≫ j) x.val
  let : Algebra A Ω := ((algebraMap U.functionField Ω).comp
    (algebraMap A U.functionField)).toAlgebra
  have : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨Q, hQ, hI⟩ := rationalFirstCoverInertia_eq_native_stalk k κ Ω c j P
  have : (show Ideal (integralClosure A Ω) from Q).IsMaximal := hQ
  obtain ⟨q, hq, hIq⟩ := originalCompactificationPlace_normalization_inertia c j x Ω Q
  refine ⟨q, hq, ?_⟩
  let q₁ : Gal(Ω/U.functionField) →* P₁ :=
    ((arithmeticFirstMk (π).toMonoidHom.ker).comp
      (fieldSourceAbsoluteGaloisHom U.functionField Ω
        (U.fromSpecStalk (genericPoint U)))).toMonoidHom
  let ab : P₁ →* B := TopologicalAbelianization.mk P₁
  have hnative := normalizationCommAlg_inertia_eq_fractionFieldInertia
    (A := A) (F := U.functionField) Q
  have hplace := hnative.trans hIq
  have hfirst := congrArg (fun H : Subgroup P₁ => H.map ab) hI
  have hmap := congrArg
    (fun H : Subgroup Gal(Ω/U.functionField) => (H.map q₁).map ab) hplace
  refine hfirst.trans (hmap.trans ?_)
  exact Subgroup.map_map _ ab q₁

/-- The native full rational cusp directions are all infinite, and
distinct actual rational cusps have finite intersection. Every field
presentation needed by the Artin theorem is supplied internally. -/
theorem rationalBoundaryAbelianInertia_separation :
    (∀ P : RB, ((rationalFirstCoverAbelianInertia k κ Ω c j P.val : Subgroup B) :
      Set B).Infinite) ∧
    ∀ P Q : RB, P ≠ Q →
      (((rationalFirstCoverAbelianInertia k κ Ω c j P.val ⊓
        rationalFirstCoverAbelianInertia k κ Ω c j Q.val : Subgroup B)) : Set B).Finite := by
  let : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  have hcurve : IsCurveOver k U.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one (j ≫ c)
      (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType k U.functionField := essFiniteType_functionField (j ≫ c)
  obtain ⟨rationalAlgebra, rationalTower, functionField, -⟩ :=
    IsCurveOver.exists_separating_ratFunc_algebra (K := k) (F := U.functionField)
  let _ : Algebra (RatFunc k) U.functionField := rationalAlgebra
  have : IsScalarTower k (RatFunc k) U.functionField := rationalTower
  have : FunctionField k U.functionField := functionField
  have : HasPrincipalDivisors k U.functionField := hcurve.toHasPrincipalDivisors
  constructor
  · intro P
    obtain ⟨Q, hQ, hI⟩ := rationalFirstCoverAbelianInertia_eq_placeImage k κ Ω c j P.val
    have : Q.IsMaximal := hQ
    have hInfinite := originalFirstPlaceInertiaImage_infinite (j ≫ c) Ω π
      (rationalCompactificationPlace c j P.val) Q
      (rationalCompactificationPlace_not_mem_interiorPlaces c j P.val P.property)
    rw [hI]
    exact Set.infinite_coe_iff.mp hInfinite
  · intro P Q hPQ
    obtain ⟨q, hq, hIq⟩ := rationalFirstCoverAbelianInertia_eq_placeImage k κ Ω c j P.val
    obtain ⟨r, hr, hIr⟩ := rationalFirstCoverAbelianInertia_eq_placeImage k κ Ω c j Q.val
    have : q.IsMaximal := hq
    have : r.IsMaximal := hr
    rw [hIq, hIr]
    apply originalFirstPlaceInertiaImage_finite_intersection (j ≫ c) Ω π
      (rationalCompactificationPlace c j P.val) (rationalCompactificationPlace c j Q.val)
      q r (rationalCompactificationPlace_not_mem_interiorPlaces c j P.val P.property)
    intro h
    exact hPQ (Subtype.ext ((rationalCompactificationPlace_injective c j) h))

/-- The actual rational boundary point is already determined by its full
inertia direction in the original first-quotient abelianization. -/
theorem rationalBoundaryAbelianInertia_injective :
    Function.Injective (fun P : RB => rationalFirstCoverAbelianInertia k κ Ω c j P.val) := by
  obtain ⟨hinf, hfinite⟩ := rationalBoundaryAbelianInertia_separation k κ Ω c j
  intro P Q h
  by_contra hPQ
  have hf := hfinite P Q hPQ
  have hInertia : rationalFirstCoverAbelianInertia k κ Ω c j P.val =
      rationalFirstCoverAbelianInertia k κ Ω c j Q.val := h
  rw [hInertia, inf_idem] at hf
  exact hinf Q hf

end AnabelianGeometry.FiniteField
