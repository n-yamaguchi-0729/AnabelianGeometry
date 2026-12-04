/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeOpenKummerSeparation
public import Nyll.AnabelianGeometry.FiniteField.PointSections.RationalPlaceFirstQuotient
public import Nyll.AnabelianGeometry.FiniteField.KummerPointSeparation
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineStandardPlace
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AlgebraicCurves.Models.Ramification.Ramification
public import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-!
# Separation on an actual split rational open model

The coordinates below are computed from the actual projective-line model and
the given open immersion. Pair functions are genuine open Kummer units on that
same open curve. Their original arithmetic first quotient distinguishes every
two rational points, including boundary points, whenever at least three rational
points are omitted and the constant field has more than two elements.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian SchemeTheory TopologicalSpace
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.FiniteField

attribute [local instance] AlgebraicCurve.CurveModel.isIntegral
  AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.smooth
attribute [local instance]
  AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring

attribute [local instance] normalizationCommAlgGaloisAction Classical.propDecidable

section Coordinates

variable (k : Type u) [Field k] {U : Scheme.{u}} [IsIntegral U]
  (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]

/-- The actual open immersion and the literal projective-line model determine
the function-field coordinate; no field equivalence is supplied as input. -/
def rationalConfigurationFunctionFieldEquiv : RatFunc k ≃+* U.functionField :=
  (projectiveLineRatFuncModel k).ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion

/-- The original projective-line coefficients, pulled back to the actual open. -/
@[reducible] def rationalConfigurationFunctionFieldAlgebra : Algebra k U.functionField :=
  ((rationalConfigurationFunctionFieldEquiv k j).toRingHom.comp
    (algebraMap k (RatFunc k))).toAlgebra

/-- The original rational point, as a place of the actual open function field. -/
def rationalConfigurationNativePlace (x : Projectivization k (k × k)) :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    Place k U.functionField := by
  let _ := rationalConfigurationFunctionFieldAlgebra k j
  exact Place.congrRingEquiv (rationalConfigurationFunctionFieldEquiv k j)
    (fun _ => rfl) (projectiveRatFuncPlace x)

/-- The computed coefficient algebra has the actual structural generic map. -/
theorem rationalConfiguration_generic_comp_base :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    U.fromSpecStalk (genericPoint U) ≫ (j ≫ (projectiveLineRatFuncModel k).toBase) =
      Spec.algebraMap k U.functionField := by
  intro kF
  have hj : DenseRange j :=
    j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  rw [← Category.assoc, ← Spec_functionFieldMap_fromSpecStalk j hj,
    Category.assoc, fromSpecStalk_genericPoint_comp_base, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  change j.functionFieldMap hj (baseToFunctionField (projectiveLineRatFuncModel k).toBase a) =
    j.functionFieldMap hj ((projectiveLineRatFuncModel k).ffEquiv
      (algebraMap k (RatFunc k) a))
  rw [(projectiveLineRatFuncModel k).ffEquiv_algebraMap]

theorem rationalConfigurationNativePlace_isRational (x : Projectivization k (k × k)) :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    (rationalConfigurationNativePlace k j x).IsRational := by
  intro kF
  apply (Place.isRational_iff_deg_eq_one _).mpr
  exact (Place.deg_congrRingEquiv (rationalConfigurationFunctionFieldEquiv k j)
    (fun _ => rfl) (projectiveRatFuncPlace x)).trans
      ((Place.isRational_iff_deg_eq_one _).mp (projectiveRatFuncPlace_isRational x))

theorem rationalConfigurationNativePlace_order
    (x : Projectivization k (k × k)) (f : RatFunc k) :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    (rationalConfigurationNativePlace k j x).ord
        (rationalConfigurationFunctionFieldEquiv k j f) =
      (projectiveRatFuncPlace x).ord f := by
  intro kF
  exact Place.ord_congrRingEquiv (rationalConfigurationFunctionFieldEquiv k j)
    (fun _ => rfl) (projectiveRatFuncPlace x) f

/-- Integral values are transported through the actual field coordinate. -/
theorem rationalConfigurationNativePlace_evalAt
    (x : Projectivization k (k × k)) (f : RatFunc k)
    (hf : f ∈ (projectiveRatFuncPlace x).toValuationSubring) :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    (rationalConfigurationNativePlace k j x).evalAt
        (rationalConfigurationFunctionFieldEquiv k j f) =
      (projectiveRatFuncPlace x).evalAt f := by
  intro kF
  apply Place.evalAt_map_eq_of_comap_eq (RingHom.id k)
    (rationalConfigurationFunctionFieldEquiv k j).toRingHom (fun _ => rfl)
    (projectiveRatFuncPlace x) (rationalConfigurationNativePlace k j x) ?_
    (projectiveRatFuncPlace_isRational x) hf
  ext z
  change (rationalConfigurationFunctionFieldEquiv k j).symm
    ((rationalConfigurationFunctionFieldEquiv k j) z) ∈
      (projectiveRatFuncPlace x).toValuationSubring ↔
    z ∈ (projectiveRatFuncPlace x).toValuationSubring
  rw [RingEquiv.symm_apply_apply]

omit [IsIntegral U] [IsOpenImmersion j] in
/-- Omission of the actual projective point gives the actual boundary place. -/
theorem projectiveRatFuncPlace_mem_openBoundary_of_omitted
    (x : Projectivization k (k × k))
    (hx : projectiveRationalPoint x ∉ Set.range j) :
    projectiveRatFuncPlace x ∈ (projectiveLineRatFuncModel k).openBoundaryPlaces j := by
  let y : closedPoints (projectiveLineRatFuncModel k).C :=
    ⟨projectiveRationalPoint x,
      isClosed_singleton_rationalPuncturePoint x.rep x.rep_ne_zero⟩
  have hy : (projectiveLineRatFuncModel k).placeOfPoint y = projectiveRatFuncPlace x :=
    projectiveLineRatFuncModel_placeOfPoint_projectiveRationalPoint k x
  rw [← hy]
  change ((projectiveLineRatFuncModel k).placeEquiv.symm
    ((projectiveLineRatFuncModel k).placeEquiv y)).val ∉ Set.range j
  rw [Equiv.symm_apply_apply]
  exact hx

/-- The actual stalk at the original projective point is the valuation ring
of the computed native place. Both maps into the open function field are kept. -/
def rationalConfigurationNativeStalkEquiv (x : Projectivization k (k × k)) :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    (projectiveLineRatFuncModel k).C.presheaf.stalk (projectiveRationalPoint x) ≃+*
      (rationalConfigurationNativePlace k j x).toValuationSubring := by
  let _ := rationalConfigurationFunctionFieldAlgebra k j
  let M := projectiveLineRatFuncModel k
  let y : closedPoints M.C :=
    ⟨projectiveRationalPoint x,
      isClosed_singleton_rationalPuncturePoint x.rep x.rep_ne_zero⟩
  have hy : M.placeOfPoint y = projectiveRatFuncPlace x :=
    projectiveLineRatFuncModel_placeOfPoint_projectiveRationalPoint k x
  let e := AlgebraicCurves.Models.Proofs.Ramification.HG1b.stalkEquivOfRange M y.val
    (projectiveRatFuncPlace x) (by rw [← hy]; exact M.range_stalk_eq y)
  exact e.trans (Place.congrValuationSubringEquiv
    (rationalConfigurationFunctionFieldEquiv k j) (fun _ => rfl) (projectiveRatFuncPlace x))

/-- The stalk equivalence uses the original generic germ, followed by the
actual open-immersion function-field map. -/
theorem rationalConfigurationNativeStalkEquiv_coe
    (x : Projectivization k (k × k))
    (a : (projectiveLineRatFuncModel k).C.presheaf.stalk (projectiveRationalPoint x)) :
    let _ : Algebra ((projectiveLineRatFuncModel k).C.presheaf.stalk
        (projectiveRationalPoint x)) (projectiveLineRatFuncModel k).C.functionField :=
      AlgebraicGeometry.stalkFunctionFieldAlgebra (projectiveLineRatFuncModel k).C _
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    ((rationalConfigurationNativeStalkEquiv k j x a :
      (rationalConfigurationNativePlace k j x).toValuationSubring) : U.functionField) =
      j.functionFieldRingEquivOfIsOpenImmersion
        (algebraMap ((projectiveLineRatFuncModel k).C.presheaf.stalk
          (projectiveRationalPoint x)) (projectiveLineRatFuncModel k).C.functionField a) := by
  intro stalkF kF
  change j.functionFieldRingEquivOfIsOpenImmersion
    ((projectiveLineRatFuncModel k).ffEquiv
      ((projectiveLineRatFuncModel k).ffEquiv.symm (algebraMap _ _ a))) = _
  rw [RingEquiv.apply_symm_apply]

end Coordinates

private theorem exists_mem_ne_and_ne_of_two_lt_card
    {A : Type*} (s : Finset A) (hs : 2 < s.card) (x y : A) :
    ∃ b ∈ s, b ≠ x ∧ b ≠ y := by
  classical
  by_contra h
  have hsub : s ⊆ ({x, y} : Finset A) := by
    intro b hb
    by_cases hbx : b = x
    · exact Finset.mem_insert.mpr (Or.inl hbx)
    · have hby : b = y := by
        by_contra hby
        exact h ⟨b, hb, hbx, hby⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hby))
  have hcard := Finset.card_le_card hsub
  have hpair : ({x, y} : Finset A).card ≤ 2 := by
    calc
      ({x, y} : Finset A).card ≤ ({y} : Finset A).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
  omega

private def rationalConfigurationPairUnit
    (k : Type u) [Field k] [Finite k] {U : Scheme.{u}} [IsIntegral U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    (a b : Projectivization k (k × k))
    (ha : projectiveRationalPoint a ∉ Set.range j)
    (hb : projectiveRationalPoint b ∉ Set.range j) :
    Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces j) (NativeKummer.finiteDegree k) := by
  refine ⟨Units.mk0 (pairRatFunc a b)
    (div_ne_zero (pairLinearRatFunc_ne_zero a.rep a.rep_ne_zero)
      (pairLinearRatFunc_ne_zero b.rep b.rep_ne_zero)), ?_⟩
  intro V hV
  have hVa : V ≠ projectiveRatFuncPlace a := by
    intro h
    exact hV (h.symm ▸ projectiveRatFuncPlace_mem_openBoundary_of_omitted k j a ha)
  have hVb : V ≠ projectiveRatFuncPlace b := by
    intro h
    exact hV (h.symm ▸ projectiveRatFuncPlace_mem_openBoundary_of_omitted k j b hb)
  change (NativeKummer.finiteDegree k : ℤ) ∣ V.ord (pairRatFunc a b)
  rw [pairRatFunc_orders, ite_eq_right hVa, ite_eq_right hVb, sub_self]
  exact dvd_zero _

/-- The original full arithmetic first quotient separates the original
rational points of a split rational open curve, including all omitted points.
The field coordinate, native places, pair functions, full inertia comparison,
and matching Frobenius lifts are constructed in the proof. -/
theorem rationalConfiguration_eq_of_firstDecompositionImage_eq
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
    {U : Scheme.{u}} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (s : Finset (Projectivization k (k × k))) (hs : 2 < s.card)
    (homit : ∀ a ∈ s, projectiveRationalPoint a ∉ Set.range j)
    (hcard : 1 < Nat.card kˣ) (x y : Projectivization k (k × k)) :
    let _ := rationalConfigurationFunctionFieldAlgebra k j
    let p := rationalConfigurationNativePlace k j x
    let p' := rationalConfigurationNativePlace k j y
    let π := arithmeticFundamentalGroupHom k κ (j ≫ (projectiveLineRatFuncModel k).toBase)
      (ξ U.functionField Ω ≫ U.fromSpecStalk (genericPoint U))
    let qFirst := (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom.comp
      (fieldSourceAbsoluteGaloisHom U.functionField Ω
        (U.fromSpecStalk (genericPoint U))).toMonoidHom
    ∀ [Algebra k Ω] [Algebra κ Ω]
      [IsScalarTower k U.functionField Ω] [IsScalarTower k κ Ω]
      [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring U.functionField Ω]
      [IsScalarTower k p.toValuationSubring Ω]
      [Algebra p'.toValuationSubring Ω]
      [IsScalarTower p'.toValuationSubring U.functionField Ω]
      [IsScalarTower k p'.toValuationSubring Ω]
      (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
      (Q' : Ideal (normalizationCommAlgCat p'.toValuationSubring Ω)) [Q'.IsMaximal],
      (qFirst.comp (normalizationDecompositionInclusion p.toValuationSubring
          U.functionField Ω Q)).range =
        (qFirst.comp (normalizationDecompositionInclusion p'.toValuationSubring
          U.functionField Ω Q')).range → x = y := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  intro kF p p' π qFirst kΩ κΩ kFΩ kκΩ pΩ pFΩ kpΩ p'Ω p'FΩ kp'Ω Q hQ Q' hQ' hD
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have hj : DenseRange j :=
    j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  let M := projectiveLineRatFuncModel k
  let S := M.openBoundaryPlaces j
  have hi (z : U) (t : closedPoints M.C) (ht : t.val = j z) : M.placeOfPoint t ∉ S :=
    M.place_not_mem_openBoundaryPlaces j z t ht
  have hbase : (ξ U.functionField Ω ≫ U.fromSpecStalk (genericPoint U)) ≫
      (j ≫ M.toBase) = ξ k Ω := by
    rw [Category.assoc, rationalConfiguration_generic_comp_base k j, ← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom
      (IsScalarTower.algebraMap_eq k U.functionField Ω).symm)
  have hp : p.IsRational := rationalConfigurationNativePlace_isRational k j x
  have hp' : p'.IsRational := rationalConfigurationNativePlace_isRational k j y
  have hI : (Q.inertia Gal(Ω/U.functionField)).map qFirst =
      (Q'.inertia Gal(Ω/U.functionField)).map qFirst :=
    rationalPlace_firstInertiaImage_eq_of_firstDecompositionImage_eq k U.functionField κ Ω
      (j ≫ M.toBase) (U.fromSpecStalk (genericPoint U)) hbase p p' hp hp' Q Q' hD
  have hord (a b z : Projectivization k (k × k))
      (ha : projectiveRationalPoint a ∉ Set.range j)
      (hb : projectiveRationalPoint b ∉ Set.range j) :
      (rationalConfigurationNativePlace k j z).ord
          (NativeKummer.openKummerFunctionUnit k (RatFunc k) M S
            (rationalConfigurationPairUnit k j a b ha hb) j hj : U.functionField) =
        (if z = a then 1 else 0) - (if z = b then 1 else 0) := by
    change (rationalConfigurationNativePlace k j z).ord
      (rationalConfigurationFunctionFieldEquiv k j (pairRatFunc a b)) = _
    rw [rationalConfigurationNativePlace_order, pairRatFunc_orders]
    simp only [projectiveRatFuncPlace_injective.eq_iff]
  by_contra hxy
  obtain ⟨b, hb, hbx, hby⟩ := exists_mem_ne_and_ne_of_two_lt_card s hs x y
  have hbomit := homit b hb
  by_cases hx : x ∈ s
  · let w := rationalConfigurationPairUnit k j x b (homit x hx) hbomit
    have hxord : p.ord
        (NativeKummer.openKummerFunctionUnit k (RatFunc k) M S w j hj : U.functionField) = 1 := by
      have h := hord x b x (homit x hx) hbomit
      simpa only [ite_true, eq_self_iff_true, ite_eq_right hbx.symm, sub_zero] using h
    have hyord : p'.ord
        (NativeKummer.openKummerFunctionUnit k (RatFunc k) M S w j hj : U.functionField) = 0 := by
      have h := hord x b y (homit x hx) hbomit
      simpa only [ite_eq_right (Ne.symm hxy), ite_eq_right hby.symm, sub_self] using h
    exact NativeKummer.openKummer_firstInertiaImage_ne_of_orders k (RatFunc k)
      M S w j hj hi Ω π hcard p p' Q Q' hxord hyord hI
  by_cases hy : y ∈ s
  · let w := rationalConfigurationPairUnit k j y b (homit y hy) hbomit
    have hyord : p'.ord
        (NativeKummer.openKummerFunctionUnit k (RatFunc k) M S w j hj : U.functionField) = 1 := by
      have h := hord y b y (homit y hy) hbomit
      simpa only [ite_true, eq_self_iff_true, ite_eq_right hby.symm, sub_zero] using h
    have hxord : p.ord
        (NativeKummer.openKummerFunctionUnit k (RatFunc k) M S w j hj : U.functionField) = 0 := by
      have h := hord y b x (homit y hy) hbomit
      simpa only [ite_eq_right hxy, ite_eq_right hbx.symm, sub_self] using h
    exact NativeKummer.openKummer_firstInertiaImage_ne_of_orders k (RatFunc k)
      M S w j hj hi Ω π hcard p' p Q' Q hyord hxord hI.symm
  obtain ⟨a, ha, hab, -⟩ := exists_mem_ne_and_ne_of_two_lt_card s hs b b
  have haomit := homit a ha
  have hxa : x ≠ a := fun h => hx (h.symm ▸ ha)
  have hxb : x ≠ b := hbx.symm
  have hya : y ≠ a := fun h => hy (h.symm ▸ ha)
  have hyb : y ≠ b := hby.symm
  let w := rationalConfigurationPairUnit k j a b haomit hbomit
  let u := NativeKummer.openKummerFunctionUnit k (RatFunc k) M S w j hj
  have hxord : p.ord (u : U.functionField) = 0 := by
    have h := hord a b x haomit hbomit
    simpa only [ite_eq_right hxa, ite_eq_right hxb, sub_self] using h
  have hyord : p'.ord (u : U.functionField) = 0 := by
    have h := hord a b y haomit hbomit
    simpa only [ite_eq_right hya, ite_eq_right hyb, sub_self] using h
  obtain ⟨d, e, hd, he, hde⟩ := rationalPlace_exists_matching_firstDecomposition_lifts
    k U.functionField κ Ω (j ≫ M.toBase) (U.fromSpecStalk (genericPoint U)) hbase
    p p' hp Q Q' hD (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  have hvalues := NativeKummer.openKummer_ordZeroValues_eq_of_firstMk_eq
    k (RatFunc k) M S w j hj hi Ω π κ p p' hp hp' Q Q' hxord hyord d e hd he hde
  have hvalues' := congrArg (fun t : kˣ => (t : k)) hvalues
  change p.evalAt (rationalConfigurationFunctionFieldEquiv k j (pairRatFunc a b)) =
    p'.evalAt (rationalConfigurationFunctionFieldEquiv k j (pairRatFunc a b)) at hvalues'
  have hf : pairRatFunc a b ≠ 0 :=
    div_ne_zero (pairLinearRatFunc_ne_zero a.rep a.rep_ne_zero)
      (pairLinearRatFunc_ne_zero b.rep b.rep_ne_zero)
  have hxorder : (projectiveRatFuncPlace x).ord (pairRatFunc a b) = 0 := by
    rw [pairRatFunc_orders]
    simp only [projectiveRatFuncPlace_injective.eq_iff,
      ite_eq_right hxa, ite_eq_right hxb, sub_self]
  have hyorder : (projectiveRatFuncPlace y).ord (pairRatFunc a b) = 0 := by
    rw [pairRatFunc_orders]
    simp only [projectiveRatFuncPlace_injective.eq_iff,
      ite_eq_right hya, ite_eq_right hyb, sub_self]
  rw [rationalConfigurationNativePlace_evalAt k j x (pairRatFunc a b)
      ((projectiveRatFuncPlace x).mem_of_ord_nonneg hf hxorder.ge),
    rationalConfigurationNativePlace_evalAt k j y (pairRatFunc a b)
      ((projectiveRatFuncPlace y).mem_of_ord_nonneg hf hyorder.ge)] at hvalues'
  exact hxy (eq_of_pairFunction_evalAt_eq a b x y hab.symm hxa hxb hyb
    (pairRatFunc a b) hf (pairRatFunc_orders a b) hvalues')

end AnabelianGeometry.FiniteField
