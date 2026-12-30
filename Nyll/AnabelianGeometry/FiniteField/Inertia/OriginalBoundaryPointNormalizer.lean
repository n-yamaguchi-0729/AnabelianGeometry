/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverPointFillingNormalizer
public import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine
public import Nyll.EtaleFundamentalGroups.Cohomology.OpenCurvePointFilling
public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Normalizers at an original rational boundary point

The intermediate curve is constructed by adjoining the specified original
boundary point to the original open. Another omitted point stays omitted
after geometric base change. The Riemann--Roch affineness theorem therefore
applies to the actual geometric filling, and the original point-filling
normalizer theorem applies without a chosen filling or an affineness premise.

The final statement retains the original open immersion, normalization,
arithmetic projection, first-quotient point and full stabilizer.
-/

@[expose] public section
universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian NeronModelInfra TopologicalSpace
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

private local instance integralOpenDominant
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

variable (k κ Ω : Type u) [Field k] [Fintype k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : U ⟶ C) [IsOpenImmersion j]
  (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
  (hboundary : P (IsLocalRing.closedPoint k) ∉ Set.range j)
  (hother : ∃ q : C, q ∉ Set.range j ∧ q ≠ P (IsLocalRing.closedPoint k))
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

include hP hboundary hother

/-- If another boundary point remains, the original full inertia
quotient at this rational boundary point has no nonidentity fixed class
for any positive Frobenius power. The actual geometric filling remains
affine by the proved open-curve affineness theorem. -/
theorem originalBoundaryPoint_inertiaQuotient_frobenius_fixed_eq_one
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      P (IsLocalRing.closedPoint k)) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
    ∀ n : ℕ, n ≠ 0 → ∀ d : D,
      arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ w : A₁ ⧸ D.subgroupOf A₁,
      decompositionInertiaQuotientConj A₁ D d w = w → w = 1 := by
  let v := P (IsLocalRing.closedPoint k)
  let V := openCurvePointFillingOpen c j v
  let i := V.ι
  let jV := openCurvePointFillingInclusion c j v
  let PV := openCurvePointFillingSection c j P
  have hfactor : jV ≫ i = j := openCurvePointFillingInclusion_comp c j v
  have hPV : PV ≫ (i ≫ c) = 𝟙 _ := openCurvePointFillingSection_structure c j P hP
  have hPVcenter : i (PV (IsLocalRing.closedPoint k)) = v :=
    congrArg (fun t : Spec (.of k) ⟶ C => t (IsLocalRing.closedPoint k))
      (openCurvePointFillingSection_comp c j P)
  have hrange : Set.range jV = ({PV (IsLocalRing.closedPoint k)} : Set V)ᶜ :=
    openCurvePointFillingInclusion_range c j P hboundary
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsIntegral V := isIntegral_of_isOpenImmersion i
  have : IsNormalIntegral V := inferInstance
  have : IsLocallyNoetherian V := isLocallyNoetherian_of_isOpenImmersion i
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (i ≫ c)
  have : SmoothOfRelativeDimension 1 (i ≫ c) := smoothOfRelativeDimension_comp 0 1 i c
  let b := specMap k κ
  have : Surjective b :=
    ⟨fun x => ⟨IsLocalRing.closedPoint κ, Subsingleton.elim _ x⟩⟩
  let Z := Limits.pullback c b
  let cκ := SmoothProperCurve.baseChange k c κ
  have : IsIntegral Z := isIntegral_pullback_Spec_field b
  let Y := Limits.pullback b (i ≫ c)
  have : Nonempty Y := by
    obtain ⟨y, -⟩ := (pullback.snd b (i ≫ c)).surjective
      (PV (IsLocalRing.closedPoint k))
    exact ⟨y⟩
  let fκ : Y ⟶ Z := pullback.lift
    (pullback.snd b (i ≫ c) ≫ i) (pullback.fst b (i ≫ c))
    ((Category.assoc _ _ _).trans pullback.condition.symm)
  have hfst : fκ ≫ pullback.fst c b = pullback.snd b (i ≫ c) ≫ i :=
    pullback.lift_fst _ _ _
  have hsnd : fκ ≫ pullback.snd c b = pullback.fst b (i ≫ c) :=
    pullback.lift_snd _ _ _
  have hpull : IsPullback (fκ ≫ pullback.snd c b)
      (pullback.snd b (i ≫ c)) b (i ≫ c) := by
    rw [hsnd]
    exact IsPullback.of_hasPullback b (i ≫ c)
  have hsmall : IsPullback fκ (pullback.snd b (i ≫ c)) (pullback.fst c b) i :=
    hpull.of_right hfst (IsPullback.of_hasPullback c b).flip
  have : IsOpenImmersion fκ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme.{u} from IsOpenImmersion)) hsmall.flip
    (inferInstance : IsOpenImmersion i)
  have hnotSurjective : ¬ Function.Surjective fκ := by
    obtain ⟨q, hqj, hqP⟩ := hother
    obtain ⟨qκ, hqκ⟩ := (pullback.fst c b).surjective q
    intro hsurj
    obtain ⟨y, hy⟩ := hsurj qκ
    have hq : i (pullback.snd b (i ≫ c) y) = q :=
      (congrArg (fun t : Y ⟶ C => t y) hfst).symm.trans
        ((congrArg (pullback.fst c b) hy).trans hqκ)
    have hmem : q ∈ V := hq ▸ (pullback.snd b (i ≫ c) y).property
    rcases (mem_openCurvePointFillingOpen c j v q).mp hmem with h | h
    · exact hqj h
    · exact hqP h
  have : IsIntegral Y := isIntegral_of_isOpenImmersion fκ
  have : IsAffine Y :=
    isAffine_of_not_surjective_openImmersion_of_isAlgClosed cκ fκ hnotSurjective
  have : Smooth (i ≫ c) := SmoothOfRelativeDimension.smooth 1 (i ≫ c)
  have : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral Y := IsNormalIntegral.of_stalks Y
    (fun y => (Smooth.isDomain_and_isIntegrallyClosed_stalk
      (pullback.fst b (i ≫ c)) y).2)
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP κ (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k κ).injective (ringChar k)
  have hfilled : ∀ z₀ : (U.genericExtensionMorphism Ω ≫ (jV ≫ i)).normalization,
      (U.genericExtensionMorphism Ω ≫ (jV ≫ i)).fromNormalization z₀ = v →
      let π := arithmeticFundamentalGroupHom k κ ((jV ≫ i) ≫ c)
        (U.genericExtensionMorphism Ω)
      let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (jV ≫ i) Ω π z₀)
      let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
      ∀ n : ℕ, n ≠ 0 → ∀ d : D,
        arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ w : A₁ ⧸ D.subgroupOf A₁,
        decompositionInertiaQuotientConj A₁ D d w = w → w = 1 := by
    intro z₀ hz₀
    have hcenter : (U.genericExtensionMorphism Ω ≫ (jV ≫ i)).fromNormalization z₀ =
        i (PV (IsLocalRing.closedPoint k)) := hz₀.trans hPVcenter.symm
    have h := firstCoverPointFilling_inertiaQuotient_frobenius_fixed_eq_one
      k κ Ω c i jV PV hPV hrange (ringChar k) z₀ hcenter
    let fixedOver (a : U ⟶ Spec (.of k)) : Prop :=
      let π := arithmeticFundamentalGroupHom k κ a (U.genericExtensionMorphism Ω)
      let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk (jV ≫ i) Ω π z₀)
      let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
      ∀ n : ℕ, n ≠ 0 → ∀ d : D,
        arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ w : A₁ ⧸ D.subgroupOf A₁,
        decompositionInertiaQuotientConj A₁ D d w = w → w = 1
    exact (congrArg fixedOver (Category.assoc jV i c)).mpr h
  let fixedAt (J : {j₀ : U ⟶ C // IsOpenImmersion j₀}) : Prop :=
    let _ : IsOpenImmersion J.val := J.property
    ∀ z₀ : (U.genericExtensionMorphism Ω ≫ J.val).normalization,
      (U.genericExtensionMorphism Ω ≫ J.val).fromNormalization z₀ = v →
      let π := arithmeticFundamentalGroupHom k κ (J.val ≫ c) (U.genericExtensionMorphism Ω)
      let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk J.val Ω π z₀)
      let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
      ∀ n : ℕ, n ≠ 0 → ∀ d : D,
        arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ w : A₁ ⧸ D.subgroupOf A₁,
        decompositionInertiaQuotientConj A₁ D d w = w → w = 1
  have hfactor' : (⟨jV ≫ i, inferInstance⟩ : {j₀ : U ⟶ C // IsOpenImmersion j₀}) =
      ⟨j, inferInstance⟩ := Subtype.ext hfactor
  have horiginal : fixedAt ⟨j, inferInstance⟩ :=
    (congrArg fixedAt hfactor').mp hfilled
  exact horiginal z hz

omit [Fintype k] in
/-- At a rational boundary point, if another boundary point remains, the
geometric normalizer of the original first-cover stabilizer equals its
original inertia intersection. The actual point filling and all of its
geometric hypotheses are constructed inside the proof. -/
theorem originalBoundaryPoint_geometric_normalizer_eq_inertia
    [Finite k]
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
  exact originalBoundaryPoint_inertiaQuotient_frobenius_fixed_eq_one
    k κ Ω c j P hP hboundary hother z hz 1 one_ne_zero d (hd.trans (pow_one _).symm)

end AnabelianGeometry.FiniteField
