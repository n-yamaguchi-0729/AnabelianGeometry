/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.OriginalPointNormalizers
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInertiaFixedDescent
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationRationality
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorFirstCoverDecomposition
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualCore
public import Mathlib.FieldTheory.KrullTopology

/-!
# Full inertia fixed vanishing at every original closed point

The arithmetic image of the actual original point stabilizer determines
finite constants over which that same point is rational. The rational
native theorem applies to its full inertia quotient for every positive
Frobenius power. The original constant-cover geometric-kernel equivalence
identifies the same full inertia quotients and retains conjugation on
representatives, so fixed vanishing descends to the original closed point.

The final statement uses only the original curve, generic field, point,
and arithmetic first quotient. No rationalization, inertia comparison,
prime component, or Frobenius fixed-vanishing premise is supplied.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

/-- Every positive Frobenius power has trivial fixed subgroup in the
full inertia quotient of the actual original first-cover stabilizer at
an arbitrary closed point. The field of rationality and its exact
arithmetic degree power are constructed from this same stabilizer. -/
theorem firstCoverNormalizationPoint_inertiaQuotient_frobenius_fixed_eq_one
    (k κ Ω : Type) [Field k] [Fintype k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
    {C U : Scheme} [IsIntegral C] [IsNormalIntegral C]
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
    let A := (arithmeticFirstProjection π).toMonoidHom.ker
    ∀ n : ℕ, n ≠ 0 → ∀ d : D,
      arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ w : A ⧸ D.subgroupOf A,
      decompositionInertiaQuotientConj A D d w = w → w = 1 := by
  classical
  intro π D A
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
      (P := (show MorphismProperty Scheme from @GeometricallyConnected))
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j ≫ c)).flip
      (inferInstance : GeometricallyConnected (j ≫ c))
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let instLΩ : Algebra W.left.functionField Ω :=
    constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  have : IsScalarTower U.functionField W.left.functionField Ω :=
    constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  have : IsSepClosure W.left.functionField Ω :=
    constantCover_isSepClosure k κ Ω (j ≫ c) E
  let _ : T1Space Gal(κ/E) := @T2Space.t1Space _ (krullTopology E κ)
    (krullTopology_t2 (K := E) (L := κ))
  let πE := arithmeticFundamentalGroupHom E κ fE (W.left.genericExtensionMorphism Ω)
  let _ : CompactSpace πE.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE
  let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W.left) jE Ω πE) :=
    firstCoverNormalizationPointAction (U := W.left) jE Ω πE
  let eN := constantCoverAbsoluteNormalizationIso k κ Ω c j E
  obtain ⟨P, hP⟩ := exists_constantCover_rationalPoint_of_normalization_arithmetic_image
    k κ Ω c j E G hfix a ha z hz le_rfl
  have hfixed :
      let DE := MulAction.stabilizer (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jE Ω πE (eN.hom z))
      let AE := (arithmeticFirstProjection πE).toMonoidHom.ker
      let _ : IsMulCommutative AE := arithmeticFirstProjection_ker_isMulCommutative πE
      ∀ n : ℕ, n ≠ 0 → ∀ d : DE,
        arithmeticFirstProjection πE d.val = FiniteField.frobeniusAlgEquivOfAlgebraic E κ ^ n →
      ∀ w : AE ⧸ DE.subgroupOf AE,
        decompositionInertiaQuotientConj AE DE d w = w → w = 1 := by
    have h := originalRationalPoint_inertiaQuotient_frobenius_fixed_eq_one E κ Ω cE jE
      P.val P.property (eN.hom z) hP.symm
    let fixedAt (q : W.left ⟶ Spec (.of E)) : Prop :=
      let πq := arithmeticFundamentalGroupHom E κ q (W.left.genericExtensionMorphism Ω)
      let _ : CompactSpace πq.toMonoidHom.ker :=
        ProCGroups.ContinuousMonoidHom.compactSpace_ker πq
      let _ : MulAction (ArithmeticFirstQuotient πq.toMonoidHom.ker)
          (FirstCoverNormalizationPoint (U := W.left) jE Ω πq) :=
        firstCoverNormalizationPointAction (U := W.left) jE Ω πq
      let Dq := MulAction.stabilizer (ArithmeticFirstQuotient πq.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (U := W.left) jE Ω πq (eN.hom z))
      let Aq := (arithmeticFirstProjection πq).toMonoidHom.ker
      let _ : IsMulCommutative Aq := arithmeticFirstProjection_ker_isMulCommutative πq
      ∀ n : ℕ, n ≠ 0 → ∀ d : Dq,
        arithmeticFirstProjection πq d.val = FiniteField.frobeniusAlgEquivOfAlgebraic E κ ^ n →
      ∀ w : Aq ⧸ Dq.subgroupOf Aq,
        decompositionInertiaQuotientConj Aq Dq d w = w → w = 1
    have htyped : fixedAt (jE ≫ cE) := h
    have hbase : jE ≫ cE = fE := constantBaseChangeOpen_structure k E c j
    exact (congrArg fixedAt hbase).mp htyped
  exact firstCover_inertiaQuotient_fixed_eq_one_of_constantCover
    k κ Ω c j E G hfix a ha z hfixed

/-- The canonical maximal pro-p and prime-to-p quotients of the same full
inertia quotient both have trivial positive Frobenius fixed subgroup.
Their actual pair of quotient maps is a product equivalence, so this
deduction retains the primary action and does not use a false fixed-point
lifting assertion for arbitrary quotients. -/
theorem firstCoverNormalizationPoint_primary_inertiaQuotient_frobenius_fixed_eq_one
    (k κ Ω : Type) [Field k] [Fintype k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
    {C U : Scheme} [IsIntegral C] [IsNormalIntegral C]
    [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (p : ℕ) [Fact p.Prime]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z}) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    let A := (arithmeticFirstProjection π).toMonoidHom.ker
    let _ : IsClosed (D.subgroupOf A : Set A) :=
      (firstCoverNormalizationPoint_decomposition_isCompact j Ω π
        (firstCoverNormalizationPointMk j Ω π z)).isClosed.preimage continuous_subtype_val
    let B := A ⧸ D.subgroupOf A
    let _ : T2Space B := inferInstance
    ∀ n : ℕ, n ≠ 0 → ∀ d : D,
      arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    let F := decompositionInertiaQuotientContinuousConj A D d
    (∀ w : B ⧸ ProCGroups.ProC.proCResidualCore (ProCGroups.FiniteGroupClass.pGroup p) B,
      ProCGroups.ProC.residualQuotientContinuousMulEquiv
        (ProCGroups.FiniteGroupClass.pGroup_hereditary p) F w = w → w = 1) ∧
    (∀ w : B ⧸ ProCGroups.ProC.proCResidualCore
        (ProCGroups.FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ)) B,
      ProCGroups.ProC.residualQuotientContinuousMulEquiv
        (ProCGroups.FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)).hereditary
          F w = w → w = 1) := by
  intro π D A hI B _hausdorff n hn d hd F
  have : TotallyDisconnectedSpace (ArithmeticFirstQuotient π.toMonoidHom.ker) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel π.toMonoidHom.ker) (arithmeticFirstKernel_isClosed π.toMonoidHom.ker)
  have : TotallyDisconnectedSpace B :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (D.subgroupOf A) hI
  apply ProCGroups.ProC.primary_primeTo_fixed_vanishing_of_fixed_vanishing p B F
  intro w hw
  change decompositionInertiaQuotientConj A D d w = w at hw
  exact firstCoverNormalizationPoint_inertiaQuotient_frobenius_fixed_eq_one
    k κ Ω c j z hz n hn d hd w hw

end AnabelianGeometry.FiniteField
