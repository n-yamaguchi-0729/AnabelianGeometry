/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.DecompositionLiftSeparation
public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.AnabelianGeometry.FiniteField.PointSections.OriginalInteriorPointNormalizer
public import Nyll.AnabelianGeometry.FiniteField.Inertia.OriginalBoundaryPointNormalizer
public import Nyll.AnabelianGeometry.FiniteField.PointSections.OriginalProperPointFillingFixed
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizerDescent
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationRationality
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Geometric normalizers of all original closed first-cover points

A rational point is either interior, has another omitted point after its
filling, or fills the original curve to its original proper compactification.
The corresponding native fixed-vanishing theorems cover these three cases.

For an arbitrary closed point, its actual decomposition arithmetic image
chooses a finite constant field. The actual normalization point becomes
rational on that same constant cover. The full geometric kernel and the
same decomposition image descend through the original first-quotient
inclusion. No rationality, model, filling or normalizer comparison is an
input to the final theorem.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

/-- Every positive Frobenius power has trivial fixed subgroup in the
actual full inertia quotient at an arbitrary original rational point.
Interior, affine boundary filling and proper boundary filling exhaust
all cases and retain the original arithmetic label. -/
theorem originalRationalPoint_inertiaQuotient_frobenius_fixed_eq_one
    (k κ Ω : Type u) [Field k] [Fintype k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
    [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      P (IsLocalRing.closedPoint k)) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    let A := (arithmeticFirstProjection π).toMonoidHom.ker
    ∀ n : ℕ, n ≠ 0 → ∀ d : D,
      arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ w : A ⧸ D.subgroupOf A,
      decompositionInertiaQuotientConj A D d w = w → w = 1 := by
  by_cases hinside : P (IsLocalRing.closedPoint k) ∈ Set.range j
  · have hrange : Set.range P ⊆ Set.range j := by
      rintro _ ⟨t, rfl⟩
      rw [show t = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
      exact hinside
    let Q := IsOpenImmersion.lift j P hrange
    have hQ : Q ≫ j = P := IsOpenImmersion.lift_fac j P hrange
    have hQbase : Q ≫ (j ≫ c) = 𝟙 _ := by
      rw [← Category.assoc, hQ, hP]
    have hcenter : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
        j (Q (IsLocalRing.closedPoint k)) :=
      hz.trans (congrArg (fun f : Spec (.of k) ⟶ C => f (IsLocalRing.closedPoint k)) hQ).symm
    exact originalInteriorPoint_inertiaQuotient_frobenius_fixed_eq_one
      k κ Ω c j Q hQbase z hcenter
  · by_cases hother : ∃ q : C, q ∉ Set.range j ∧ q ≠ P (IsLocalRing.closedPoint k)
    · exact originalBoundaryPoint_inertiaQuotient_frobenius_fixed_eq_one
        k κ Ω c j P hP hinside hother z hz
    · have hrange : Set.range j = ({P (IsLocalRing.closedPoint k)} : Set C)ᶜ := by
        ext x
        change x ∈ Set.range j ↔ x ≠ P (IsLocalRing.closedPoint k)
        constructor
        · intro hx he
          exact hinside (he ▸ hx)
        · intro hx
          by_contra hxj
          exact hother ⟨x, hxj, hx⟩
      exact originalProperBoundaryPoint_inertiaQuotient_frobenius_fixed_eq_one
        k κ c j P hP hrange Ω z hz

/-- The three actual rational-point cases exhaust the original affine
curve and its boundary. Full inertia is retained in each case. -/
theorem originalRationalPoint_geometric_normalizer_eq_inertia
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
    [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      P (IsLocalRing.closedPoint k)) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    (Subgroup.normalizer D).subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker =
      D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  let : Fintype k := Fintype.ofFinite k
  intro π D
  obtain ⟨d, hd⟩ := firstCoverNormalizationPoint_exists_arithmetic_lift_of_rational
    k κ Ω c j P hP z hz (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  apply normalizer_subgroupOf_eq_inertia_of_no_fixed
    (arithmeticFirstProjection π).toMonoidHom.ker D d
  exact originalRationalPoint_inertiaQuotient_frobenius_fixed_eq_one
    k κ Ω c j P hP z hz 1 one_ne_zero d (hd.trans (pow_one _).symm)

/-- Every original closed point of the first cover has geometric normalizer
equal to its original full inertia intersection. The finite constants and
the rational point used in the proof are supplied by its actual arithmetic
decomposition image. No arithmetic-surjectivity hypothesis is imposed on
the original closed point. -/
theorem firstCoverNormalizationPoint_geometric_normalizer_eq_inertia
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
    [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z}) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    (Subgroup.normalizer D).subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker =
      D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  classical
  intro π D
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  have : GeometricallyConnected c := by
    constructor
    intro K instK y Z fst snd h
    have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y fst snd h
    infer_instance
  let G : OpenSubgroup Gal(κ/k) :=
    ⟨D.map (arithmeticFirstProjection π).toMonoidHom,
      firstCoverNormalizationPoint_arithmeticImage_isOpen k κ Ω c j z hz⟩
  obtain ⟨E, hfin, hfix, a, ha⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply G
  have : FiniteDimensional k E := hfin
  have : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsAlgClosure E κ := ⟨inferInstance, inferInstance⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let W := (AlgebraicGeometry.FiniteEtale.pullback (j ≫ c)).obj
    (originalConstantFieldCover k E)
  let cE := constantBaseChangeCompactificationStructure k E c
  let jE := constantBaseChangeOpen k E c j
  let fE := Limits.pullback.fst (originalConstantFieldCover k E).hom (j ≫ c)
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsNormalIntegral W.left := isNormalIntegral_left_of_isConnected_finiteEtale W
  have : IsLocallyNoetherian W.left := isLocallyNoetherian_left_finiteEtale W
  have : IsAffineHom (show W.left ⟶ U from W.hom) :=
    (show IsFiniteEtale W.hom from W.2).toIsFinite.toIsAffineHom
  have : IsAffine W.left := isAffine_of_isAffineHom (X := W.left) (Y := U) W.hom
  have : SmoothOfRelativeDimension 1 cE := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  have : GeometricallyIntegral cE := inferInstanceAs
    (GeometricallyIntegral (Limits.pullback.fst (originalConstantFieldCover k E).hom c))
  have : GeometricallyConnected (jE ≫ cE) := by
    rw [constantBaseChangeOpen_structure]
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme.{u} from @GeometricallyConnected))
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j ≫ c)).flip
      (inferInstance : GeometricallyConnected (j ≫ c))
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let instLΩ : Algebra W.left.functionField Ω :=
    constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  have : IsScalarTower U.functionField W.left.functionField Ω :=
    constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  have : IsSepClosure W.left.functionField Ω :=
    constantCover_isSepClosure k κ Ω (j ≫ c) E
  let πE := arithmeticFundamentalGroupHom E κ fE (W.left.genericExtensionMorphism Ω)
  let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) :=
    firstCoverNormalizationPointAction (U := W.left) jE Ω πE
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E
  obtain ⟨P, hP⟩ := exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    k κ Ω c j E G hfix a ha z hz le_rfl
  have hnormal :
      let DE := MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jE Ω πE (eN.hom z))
      (Subgroup.normalizer DE).subgroupOf (arithmeticFirstProjection πE).toMonoidHom.ker =
        DE.subgroupOf (arithmeticFirstProjection πE).toMonoidHom.ker := by
    have h := originalRationalPoint_geometric_normalizer_eq_inertia E κ Ω cE jE
      P.val P.property (eN.hom z) hP.symm
    let normalizerAt (q : W.left ⟶ Spec (.of E)) : Prop :=
      let πq := arithmeticFundamentalGroupHom E κ q (W.left.genericExtensionMorphism Ω)
      let _ : MulAction (ArithmeticFirstQuotient πq.toMonoidHom.ker)
          (FirstCoverNormalizationPoint (U := W.left) jE Ω πq) :=
        firstCoverNormalizationPointAction (U := W.left) jE Ω πq
      let Dq := MulAction.stabilizer (ArithmeticFirstQuotient πq.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jE Ω πq (eN.hom z))
      (Subgroup.normalizer Dq).subgroupOf (arithmeticFirstProjection πq).toMonoidHom.ker =
        Dq.subgroupOf (arithmeticFirstProjection πq).toMonoidHom.ker
    have htyped : normalizerAt (jE ≫ cE) := h
    have hbase : jE ≫ cE = fE := constantBaseChangeOpen_structure k E c j
    exact (congrArg normalizerAt hbase).mp htyped
  exact firstCover_geometric_normalizer_eq_of_constantCover
    k κ Ω c j E G hfix a ha z hnormal

end AnabelianGeometry.FiniteField
