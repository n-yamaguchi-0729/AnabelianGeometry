/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceCurveModel
public import Nyll.SchemeTheory.LocalGeometry.RationalSectionCenters
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CurveRayArtinKernel
public import Nyll.EtaleFundamentalGroups.Inertia.StalkPlaceArtinImage
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.EtaleFundamentalGroups.Inertia.AffineNormalizationStalkDecomposition
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# The original compactification points as places of the open function field

The literal generic morphism of the open curve constructs a curve model on
the given compactification and with the given open function field. Its
closed-point places have precisely the images of the original local rings.
The open immersion identifies those images at interior points, so an
omitted compactification point gives an actual boundary place of the open.

Transporting the local ring to that valuation ring inside the same supplied
closure preserves the full normalization inertia. Rational points give
distinct such places. No compactification comparison, boundary-place
classification, or equality of inertia groups is an input.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups NeronModelInfra
open scoped AlgebraicCurve.Place

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

private theorem openGenericSourceRingEquiv
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (j : U ⟶ C) [IsOpenImmersion j] :
    (genericFieldSourceRingEquiv (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
      j.denseFieldMap j.denseRange := by
  have h : CommRingCat.ofHom
      (genericFieldSourceRingEquiv (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
      CommRingCat.ofHom (j.denseFieldMap j.denseRange) := by
    apply Spec.map_injective
    apply (cancel_mono (C.fromSpecStalk (genericPoint C))).mp
    exact (genericFieldSourceIso_hom_fromSpecStalk
      (U.fromSpecStalk (genericPoint U) ≫ j)).trans
        (Spec_functionFieldMap_fromSpecStalk j j.denseRange).symm
  exact congrArg CommRingCat.Hom.hom h

private theorem openGenericSource_stalk_range
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (j : U ⟶ C) [IsOpenImmersion j] (x : U) :
    let _ : Algebra (C.presheaf.stalk (j x)) U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) (j x)
    (algebraMap (C.presheaf.stalk (j x)) U.functionField).range =
      (algebraMap (U.presheaf.stalk x) U.functionField).range := by
  intro stalkAlgebra
  have hcoeff (a : C.presheaf.stalk (j x)) :
      algebraMap (C.presheaf.stalk (j x)) U.functionField a =
        algebraMap (U.presheaf.stalk x) U.functionField (j.stalkMap x a) := by
    change (genericFieldSourceRingEquiv
      (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom
        (algebraMap (C.presheaf.stalk (j x)) C.functionField a) = _
    rw [openGenericSourceRingEquiv j]
    exact j.functionFieldMap_algebraMap_stalk j.denseRange x a
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨j.stalkMap x b, (hcoeff b).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).2 b
    exact ⟨a, (hcoeff a).trans
      (congrArg (algebraMap (U.presheaf.stalk x) U.functionField) ha)⟩

private theorem eq_of_genericFieldSourceStalk_range_eq
    {k K : Type u} [Field k] [Field K]
    {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of k)) [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (p : Spec (.of K) ⟶ C) [IsDominant p] [IsPreimmersion p] (x y : C) :
    let _ : Algebra (C.presheaf.stalk x) K := genericFieldSourceStalkAlgebra p x
    let _ : Algebra (C.presheaf.stalk y) K := genericFieldSourceStalkAlgebra p y
    (algebraMap (C.presheaf.stalk x) K).range =
      (algebraMap (C.presheaf.stalk y) K).range → x = y := by
  intro stalkX stalkY h
  apply eq_of_range_stalk_eq c x y
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    have hb : algebraMap (C.presheaf.stalk x) K b ∈
        (algebraMap (C.presheaf.stalk y) K).range := by
      rw [← h]
      exact ⟨b, rfl⟩
    obtain ⟨d, hd⟩ := hb
    exact ⟨d, (genericFieldSourceRingEquiv p).injective hd⟩
  · rintro ⟨b, rfl⟩
    have hb : algebraMap (C.presheaf.stalk y) K b ∈
        (algebraMap (C.presheaf.stalk x) K).range := by
      rw [h]
      exact ⟨b, rfl⟩
    obtain ⟨d, hd⟩ := hb
    exact ⟨d, (genericFieldSourceRingEquiv p).injective hd⟩

section Compactification

variable {k : Type u} [Field k] {C U : Scheme.{u}}
  [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]

/-- A closed point of the original compactification, expressed as a place
of the original open function field through its actual generic morphism. -/
def originalCompactificationPlace (x : closedPoints C) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    Place k U.functionField := by
  intro baseAlgebra
  let g := U.fromSpecStalk (genericPoint U) ≫ j
  have hbase : g ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j ≫ c)
  exact (CurveModel.ofGenericFieldSource c g hbase).placeOfPoint x

/-- Distinct original closed points give distinct places in that same
function field. -/
theorem originalCompactificationPlace_injective :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    Function.Injective (originalCompactificationPlace c j) := by
  intro baseAlgebra
  let g := U.fromSpecStalk (genericPoint U) ≫ j
  have hbase : g ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j ≫ c)
  exact (CurveModel.ofGenericFieldSource c g hbase).placeOfPoint_bijective.1

/-- The valuation ring is exactly the image of the original local ring
through the specified generic source. -/
theorem originalCompactificationPlace_range (x : closedPoints C) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra (C.presheaf.stalk x.val) U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) x.val
    (algebraMap (C.presheaf.stalk x.val) U.functionField).range =
      (originalCompactificationPlace c j x).toValuationSubring.toSubring := by
  intro baseAlgebra stalkAlgebra
  let g := U.fromSpecStalk (genericPoint U) ≫ j
  have hbase : g ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j ≫ c)
  exact (CurveModel.ofGenericFieldSource c g hbase).range_stalk_eq x

/-- An actual omitted compactification point is outside the actual set
of interior places used by the original curve Artin map. -/
theorem originalCompactificationPlace_not_mem_interiorPlaces
    (x : closedPoints C) (hx : x.val ∉ Set.range j) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    originalCompactificationPlace c j x ∉ curveInteriorPlaces (j ≫ c) := by
  intro baseAlgebra h
  obtain ⟨u, -, hu⟩ := h
  let g := U.fromSpecStalk (genericPoint U) ≫ j
  let : Algebra (C.presheaf.stalk x.val) U.functionField :=
    genericFieldSourceStalkAlgebra g x.val
  let : Algebra (C.presheaf.stalk (j u)) U.functionField :=
    genericFieldSourceStalkAlgebra g (j u)
  have hsame : (algebraMap (C.presheaf.stalk x.val) U.functionField).range =
      (algebraMap (C.presheaf.stalk (j u)) U.functionField).range := by
    rw [originalCompactificationPlace_range c j x, openGenericSource_stalk_range j u]
    exact hu.symm
  have hxu := eq_of_genericFieldSourceStalk_range_eq c g x.val (j u) hsame
  exact hx ⟨u, hxu.symm⟩

attribute [local instance]
  AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring

/-- Every original normalization prime above the compactification stalk
has a place-normalization prime in the same supplied closure with identical
full inertia in the same absolute Galois group. -/
theorem originalCompactificationPlace_normalization_inertia
    (x : closedPoints C) (Ω : Type u) [Field Ω]
    [Algebra U.functionField Ω] [Algebra.IsAlgebraic U.functionField Ω] :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let A := C.presheaf.stalk x.val
    let _ : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (U.fromSpecStalk (genericPoint U) ≫ j) x.val
    let _ : IsFractionRing A U.functionField :=
      genericFieldSourceStalk_isFractionRing (U.fromSpecStalk (genericPoint U) ≫ j) x.val
    let _ : Algebra A Ω := ((algebraMap U.functionField Ω).comp
      (algebraMap A U.functionField)).toAlgebra
    let _ : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _ : MulSemiringAction Gal(Ω/U.functionField) (integralClosure A Ω) :=
      IsIntegralClosure.MulSemiringAction A U.functionField Ω (integralClosure A Ω)
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let v := originalCompactificationPlace c j x
      let _ : MulSemiringAction Gal(Ω/U.functionField)
          (integralClosure v.toValuationSubring Ω) :=
        IsIntegralClosure.MulSemiringAction v.toValuationSubring U.functionField Ω
          (integralClosure v.toValuationSubring Ω)
      ∃ q : Ideal (integralClosure v.toValuationSubring Ω), q.IsMaximal ∧
        Q.inertia Gal(Ω/U.functionField) = q.inertia Gal(Ω/U.functionField) := by
  intro baseAlgebra A stalkAlgebra fraction extensionAlgebra tower action Q hQ v placeAction
  exact exists_placeNormalizationPrime_inertia_eq_of_range A Ω v
    (originalCompactificationPlace_range c j x) Q

end Compactification

section Rational

variable {k : Type u} [Field k] {C U : Scheme.{u}}
  [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]

/-- An actual rational compactification point determines a place of the
literal open function field, with its original structural coefficients. -/
def rationalCompactificationPlace (P : SchemeHomOver (𝟙 (Spec (.of k))) c) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    Place k U.functionField :=
  originalCompactificationPlace c j
    ⟨P.val (IsLocalRing.closedPoint k),
      mem_closedPoints_iff.mpr (rationalPoint_center_isClosed k c P)⟩

/-- Distinct actual rational morphisms have distinct original places. -/
theorem rationalCompactificationPlace_injective :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    Function.Injective (rationalCompactificationPlace c j) := by
  intro baseAlgebra P Q h
  apply Subtype.ext
  apply Scheme.rationalSections_eq_of_center_eq c P.val Q.val P.property Q.property
  exact congrArg Subtype.val ((originalCompactificationPlace_injective c j) h)

/-- A rational point omitted by the original open is an actual boundary
place for its original Artin quotient. -/
theorem rationalCompactificationPlace_not_mem_interiorPlaces
    (P : SchemeHomOver (𝟙 (Spec (.of k))) c)
    (hP : P.val (IsLocalRing.closedPoint k) ∉ Set.range j) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    rationalCompactificationPlace c j P ∉ curveInteriorPlaces (j ≫ c) :=
  originalCompactificationPlace_not_mem_interiorPlaces c j
    ⟨P.val (IsLocalRing.closedPoint k),
      mem_closedPoints_iff.mpr (rationalPoint_center_isClosed k c P)⟩ hP

end Rational

end EtaleFundamentalGroups.Inertia
