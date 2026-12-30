/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.OriginalOpenPointFillingFixed
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorStalkInertia
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage

/-!
# Original first-cover normalizers at rational interior points

The original normalization point is localized in the actual stalk of the
open curve. Full inertia there maps trivially through the original generic
source. The rational residue sequence supplies an actual Frobenius in the
same decomposition image. Affine fixed vanishing on the whole geometric
abelian kernel then identifies the geometric normalizer. No local prime,
model comparison, fixed-vanishing assertion or geometric-base-change
affineness is an input.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian TopologicalSpace NeronModelInfra
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

attribute [local instance] normalizationInertiaImageAction normalizationCommAlgGaloisAction

private local instance integralOpenDominant
    {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

/-- Every positive Frobenius power has no nonidentity fixed class in the
full inertia quotient at the actual rational interior point. Strict-local
unramifiedness identifies its full inertia with the trivial subgroup. -/
theorem originalInteriorPoint_inertiaQuotient_frobenius_fixed_eq_one
    (k κ Ω : Type uGeom) [Field k] [Fintype k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
    {C U : Scheme.{uGeom}} [IsIntegral C] [IsNormalIntegral C]
    [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (P : Spec (.of k) ⟶ U) (hP : P ≫ (j ≫ c) = 𝟙 _)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      j (P (IsLocalRing.closedPoint k))) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
    ∀ n : ℕ, n ≠ 0 → ∀ d : D,
      arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
    ∀ w : A₁ ⧸ D.subgroupOf A₁,
      decompositionInertiaQuotientConj A₁ D d w = w → w = 1 := by
  intro π D A₁ n hn d hd w hw
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  have : Smooth (j ≫ c) := SmoothOfRelativeDimension.smooth 1 (j ≫ c)
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (j ≫ c)
  let b := specMap k κ
  let Y := pullback b (j ≫ c)
  have : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace b
    (pullback.snd b (j ≫ c)) (pullback.fst b (j ≫ c))
    (IsPullback.of_hasPullback b (j ≫ c)).flip
  have : IsIntegral Y := isIntegral_of_smooth_of_preconnectedSpace (pullback.fst b (j ≫ c))
  have : IsAffine Y := isAffine_of_isAffineHom (pullback.snd b (j ≫ c))
  have : IsIntegrallyClosed Γ(Spec (.of κ), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral Y := IsNormalIntegral.of_stalks Y
    (fun y => (Smooth.isDomain_and_isIntegrallyClosed_stalk
      (pullback.fst b (j ≫ c)) y).2)
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP κ (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k κ).injective (ringChar k)
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  let g := U.fromSpecStalk (genericPoint U)
  have : IsDominant g := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
  have hgbase : g ≫ (j ≫ c) = ξ k F :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (j ≫ c) (genericPoint U)
  let v := P (IsLocalRing.closedPoint k)
  let A := U.presheaf.stalk v
  let : Algebra k A := stalkAlgebra (j ≫ c) v
  let : Algebra A F := genericFieldSourceStalkAlgebra g v
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing g v
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hlocal := firstCoverNormalizationPoint_exists_stalkPrime j (𝟙 U) Ω π
  obtain ⟨Q, hQ, hD⟩ := hlocal z v hz
  change Ideal (SchemeTheory.normalizationCommAlgCat A Ω) at Q
  have : Q.IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  have : IsScalarTower k A F := genericFieldSourceStalk_isScalarTower g v (j ≫ c) hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k F Ω, IsScalarTower.algebraMap_eq k A F,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom (j ≫ c) P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker (j ≫ c) P hP
  let normalizationAction : MulSemiringAction Gal(Ω/F) (SchemeTheory.normalizationCommAlgCat A Ω) :=
    normalizationCommAlgGaloisAction A F Ω
  let q := fieldSourceAbsoluteGaloisHom F Ω g
  let I := (Q.inertia Gal(Ω/F)).map q.toMonoidHom
  have hI : I = ⊥ :=
    @genericFieldSourceStalk_inertia_image_eq_bot U _ _ F Ω _ _ _ _ _ g _ _ v
      (show Ideal (integralClosure A Ω) from Q) hQ
  have hxi : (ξ F Ω ≫ g) ≫ (j ≫ c) = ξ k Ω := by
    rw [Category.assoc, hgbase, fieldGeometricPoint_comp k F Ω]
  have hcap : D ⊓ A₁ = ⊥ := by
    let ρ : π₁ᵉᵗ(ξ F Ω ≫ g) →* ArithmeticFirstQuotient π.toMonoidHom.ker :=
      (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
    let D₀ : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) :=
      ((ρ.comp q.toMonoidHom).comp (normalizationDecompositionInclusion A F Ω Q)).range
    have hD₀ : D = D₀ := by
      dsimp only [D, D₀, ρ, q]
      exact hD
    have hnative : D₀ ⊓ A₁ = I.map ρ := by
      change D₀ ⊓ A₁ = ((Q.inertia Gal(Ω/F)).map q.toMonoidHom).map ρ
      rw [Subgroup.map_map]
      exact normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
        k A F κ Ω Q r hr (j ≫ c) g hxi ρ
        (arithmeticFirstProjection π).toMonoidHom rfl
    have hzero : I.map ρ = ⊥ :=
      (congrArg (fun J : Subgroup π₁ᵉᵗ(ξ F Ω ≫ g) => J.map ρ) hI).trans
        (Subgroup.map_bot ρ)
    exact (congrArg (fun J : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
      J ⊓ A₁) hD₀).trans (hnative.trans hzero)
  have hsub : D.subgroupOf A₁ = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro a ha
    apply Subtype.ext
    exact (Subgroup.mem_bot.mp (hcap ▸ (show (a : ArithmeticFirstQuotient
      π.toMonoidHom.ker) ∈ D ⊓ A₁ from ⟨ha, a.property⟩)))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (D.subgroupOf A₁) w
  change QuotientGroup.mk' (D.subgroupOf A₁) (MulAut.conjNormal d.val a) =
    QuotientGroup.mk' (D.subgroupOf A₁) a at hw
  have ha : MulAut.conjNormal d.val a = a := by
    have hmem := QuotientGroup.eq.mp hw
    rw [hsub] at hmem
    exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem)
  have hzero : a = (1 : A₁) :=
    originalAffineArithmeticFirstKernel_frobenius_fixed_eq_one
      c j (ringChar k) F Ω g hgbase n hn d.val hd a ha
  change QuotientGroup.mk' (D.subgroupOf A₁) a = 1
  exact (congrArg (QuotientGroup.mk' (D.subgroupOf A₁)) hzero).trans
    (map_one (QuotientGroup.mk' (D.subgroupOf A₁)))

/-- The geometric normalizer of the original stabilizer at a rational
interior point is its original inertia intersection. In particular that
intersection is trivial, by full strict-local inertia vanishing. -/
theorem originalInteriorPoint_geometric_normalizer_eq_inertia
    (k κ Ω : Type uGeom) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
    {C U : Scheme.{uGeom}} [IsIntegral C] [IsNormalIntegral C]
    [IsAffine U] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (P : Spec (.of k) ⟶ U) (hP : P ≫ (j ≫ c) = 𝟙 _)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      j (P (IsLocalRing.closedPoint k))) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let D := MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)
    (Subgroup.normalizer D).subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker =
      D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  intro π D
  let : Fintype k := Fintype.ofFinite k
  have hPbase : (P ≫ j) ≫ c = 𝟙 _ := by
    rw [Category.assoc]
    exact hP
  obtain ⟨d, hd⟩ := firstCoverNormalizationPoint_exists_arithmetic_lift_of_rational
    k κ Ω c j (P ≫ j) hPbase z hz (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  apply normalizer_subgroupOf_eq_inertia_of_no_fixed
    (arithmeticFirstProjection π).toMonoidHom.ker D d
  exact originalInteriorPoint_inertiaQuotient_frobenius_fixed_eq_one
    k κ Ω c j P hP z hz 1 one_ne_zero d (hd.trans (pow_one _).symm)

end AnabelianGeometry.FiniteField
