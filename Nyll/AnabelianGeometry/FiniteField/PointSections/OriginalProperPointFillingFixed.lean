/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.ProperArithmeticFixedPoints
public import Nyll.AnabelianGeometry.FiniteField.DecompositionLiftSeparation
public import Nyll.EtaleFundamentalGroups.Cohomology.OpenCurveArithmeticFilling
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.RationalFirstCoverArithmeticImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The original rational boundary point whose filling is proper

When the original complement is one rational point, filling it gives the
original proper compactification. Its rational point is the same boundary
section. Native proper fixed vanishing and the original full-inertia filling
comparison therefore identify the geometric normalizer of the actual
first-cover point stabilizer. All original generic-source maps are retained.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian SchemeTheory TopologicalSpace NeronModelInfra
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

attribute [local instance] normalizationInertiaImageAction

variable (k κ : Type uGeom) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  {C U : Scheme.{uGeom}} [IsIntegral C] [IsNormalIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : U ⟶ C) [IsOpenImmersion j]
  (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
  (hrange : Set.range j = ({P (IsLocalRing.closedPoint k)} : Set C)ᶜ)

section LocalPrime

variable (K Ω : Type uGeom) [Field K] [Field Ω]
  [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
  [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
  [IsSepClosure K Ω] [IsSepClosed Ω]
  (g : Spec (.of K) ⟶ U) [IsDominant g] [IsPreimmersion g]
  (hgbase : (g ≫ j) ≫ c = ξ k K)

include hP hrange hgbase

/-- Full original inertia is the kernel of the proper filling, and the
native proper theorem kills every class fixed by a positive Frobenius power. -/
theorem originalProperPointFilling_frobenius_fixed_eq_one :
    let : IsDominant (g ≫ j) :=
      ⟨(j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).comp
        g.denseRange j.continuous⟩
    let v := P (IsLocalRing.closedPoint k)
    let A := C.presheaf.stalk v
    let : Algebra k A := stalkAlgebra c v
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) v
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) v
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) xi
      let I := (Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom
      let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
        (arithmeticFirstProjection π).toMonoidHom.ker
      ∀ (n : ℕ), n ≠ 0 → ∀ (δ : π₁ᵉᵗ(xi)),
        π δ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ a : (arithmeticFirstProjection π).toMonoidHom.ker,
        QuotientGroup.mk' J (MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker δ) a) =
          QuotientGroup.mk' J a → QuotientGroup.mk' J a = 1 := by
  intro compositeDominant v A instkA instAK fraction instAΩ tower Q hQ xi π I J
    n hn δ hδ a ha
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  obtain ⟨e, -, he⟩ := exists_singlePointOpenArithmeticFillingEquiv k κ K Ω
    c P hP j hrange g hgbase Q
  let xiC := xi ≫ j
  let πC := arithmeticFundamentalGroupHom k κ c xiC
  let f := fundamentalGroupHom j xi
  have hvanish : ∀ δ₁ : ArithmeticFirstQuotient πC.toMonoidHom.ker,
      arithmeticFirstProjection πC δ₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ w : (arithmeticFirstProjection πC).toMonoidHom.ker,
        MulAut.conjNormal δ₁ w = w → w = 1 := by
    have h := properArithmeticFirstKernel_frobenius_fixed_eq_one (k := k) (κ := κ)
      c P hP K Ω (g ≫ j) hgbase n hn
    have hpoint : ξ K Ω ≫ (g ≫ j) = xiC := (Category.assoc (ξ K Ω) g j).symm
    exact (congrArg (fun t : Spec (.of Ω) ⟶ C =>
      let ρ := arithmeticFundamentalGroupHom k κ c t
      ∀ δ₁ : ArithmeticFirstQuotient ρ.toMonoidHom.ker,
        arithmeticFirstProjection ρ δ₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
        ∀ w : (arithmeticFirstProjection ρ).toMonoidHom.ker,
          MulAut.conjNormal δ₁ w = w → w = 1) hpoint).mp h
  have hfδ : πC (f δ) = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (arithmeticFundamentalGroupHom_comp k κ j c xi δ).trans hδ
  have hfixed : MulAut.conjNormal (arithmeticFirstMk πC.toMonoidHom.ker (f δ))
      (e (QuotientGroup.mk' J a)) = e (QuotientGroup.mk' J a) :=
    (he δ a).symm.trans (congrArg e ha)
  have hzero := hvanish (arithmeticFirstMk πC.toMonoidHom.ker (f δ)) hfδ
    (e (QuotientGroup.mk' J a)) hfixed
  exact e.injective (hzero.trans e.map_one.symm)

/-- Every positive Frobenius power has trivial fixed subgroup in the
actual local first-cover quotient by the full decomposition inertia.
The equality with the filling kernel is proved from the original local
residue sequence, and the arithmetic representative is lifted internally. -/
theorem originalProperPointFilling_inertiaQuotient_frobenius_fixed_eq_one :
    let : IsDominant (g ≫ j) :=
      ⟨(j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).comp
        g.denseRange j.continuous⟩
    let v := P (IsLocalRing.closedPoint k)
    let A := C.presheaf.stalk v
    let : Algebra k A := stalkAlgebra c v
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) v
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) v
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) xi
      let q := fieldSourceAbsoluteGaloisHom K Ω g
      let D := (((arithmeticFirstMk π.toMonoidHom.ker).comp q).toMonoidHom.comp
        (normalizationDecompositionInclusion A K Ω Q)).range
      let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
      ∀ n : ℕ, n ≠ 0 → ∀ d : D,
        arithmeticFirstProjection π d.val = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ w : A₁ ⧸ D.subgroupOf A₁,
        decompositionInertiaQuotientConj A₁ D d w = w → w = 1 := by
  intro compositeDominant v A instkA instAK fraction instAΩ tower Q hQ xi π q D A₁
    n hn d hd w hw
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q).IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  have : IsScalarTower k A K := genericFieldSourceStalk_isScalarTower (g ≫ j) v c hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k K Ω, IsScalarTower.algebraMap_eq k A K,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom c P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker c P hP
  have hxi : xi ≫ (j ≫ c) = ξ k Ω := by
    calc
      _ = ξ K Ω ≫ ((g ≫ j) ≫ c) := by simp only [xi, Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun h => ξ K Ω ≫ h) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let I := (Q.inertia Gal(Ω/K)).map q.toMonoidHom
  let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf A₁
  have hcap : D ⊓ A₁ = I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom := by
    have hnative := normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
      k A K κ Ω Q r hr (j ≫ c) g hxi
      (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
      (arithmeticFirstProjection π).toMonoidHom rfl
    have haction := normalizationCommAlg_inertia_eq_fractionFieldInertia
      (A := A) (F := K) (Ω := Ω) (show Ideal (normalizationCommAlgCat A Ω) from Q)
    exact hnative.trans
      ((congrArg (fun H : Subgroup Gal(Ω/K) =>
        H.map ((arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom.comp q.toMonoidHom))
          haction).trans
        (Subgroup.map_map (Q.inertia Gal(Ω/K))
          (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom q.toMonoidHom).symm)
  have hJ : D.subgroupOf A₁ = J := by
    ext a
    change (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈ D ↔
      (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈
        I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
    constructor
    · intro ha
      exact hcap ▸ (show (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈ D ⊓ A₁
        from ⟨ha, a.property⟩)
    · intro ha
      exact (hcap.symm ▸ ha).1
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (D.subgroupOf A₁) w
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) d.val
  have hlabel : π δ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (congrArg (arithmeticFirstProjection π) hδ).trans hd
  change QuotientGroup.mk' (D.subgroupOf A₁) (MulAut.conjNormal d.val a) =
    QuotientGroup.mk' (D.subgroupOf A₁) a at hw
  change QuotientGroup.mk' (D.subgroupOf A₁) a = 1
  rw [← hδ, hJ] at hw
  rw [hJ]
  exact originalProperPointFilling_frobenius_fixed_eq_one k κ c j P hP hrange K Ω
    g hgbase Q n hn δ hlabel a hw

omit [Fintype k] in
/-- The native proper filling identifies the geometric normalizer of the
same original rational decomposition image with its full inertia intersection. -/
theorem originalProperPointFilling_geometric_normalizer_eq_inertia [Finite k] :
    let : IsDominant (g ≫ j) :=
      ⟨(j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).comp
        g.denseRange j.continuous⟩
    let v := P (IsLocalRing.closedPoint k)
    let A := C.presheaf.stalk v
    let : Algebra k A := stalkAlgebra c v
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) v
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) v
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) xi
      let q := fieldSourceAbsoluteGaloisHom K Ω g
      let D := (((arithmeticFirstMk π.toMonoidHom.ker).comp q).toMonoidHom.comp
        (normalizationDecompositionInclusion A K Ω Q)).range
      (Subgroup.normalizer D).subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker =
        D.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  let : Fintype k := Fintype.ofFinite k
  intro compositeDominant v A instkA instAK fraction instAΩ tower Q hQ xi π q D
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q).IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  have : IsScalarTower k A K := genericFieldSourceStalk_isScalarTower (g ≫ j) v c hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k K Ω, IsScalarTower.algebraMap_eq k A K,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom c P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker c P hP
  have hxi : xi ≫ (j ≫ c) = ξ k Ω := by
    calc
      _ = ξ K Ω ≫ ((g ≫ j) ≫ c) := by simp only [xi, Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun h => ξ K Ω ≫ h) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
  obtain ⟨δ, hδ, hlabel⟩ :=
    (normalLocal_arithmetic_decomposition_image_data k A K κ Ω Q r hr
      (j ≫ c) g hxi).2.2 (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  let d : D := ⟨arithmeticFirstMk π.toMonoidHom.ker δ, by
    obtain ⟨d₀, hd₀⟩ := hδ
    exact ⟨d₀, congrArg (arithmeticFirstMk π.toMonoidHom.ker) hd₀⟩⟩
  apply normalizer_subgroupOf_eq_inertia_of_no_fixed A₁ D d
  exact originalProperPointFilling_inertiaQuotient_frobenius_fixed_eq_one
    k κ c j P hP hrange K Ω g hgbase Q 1 one_ne_zero d (hlabel.trans (pow_one _).symm)

end LocalPrime

include hP hrange

/-- The full inertia quotient of the original boundary point has no
nonidentity fixed class under any positively labelled Frobenius lift.
The proper filling and its local normalization prime are the original ones. -/
theorem originalProperBoundaryPoint_inertiaQuotient_frobenius_fixed_eq_one
    [IsNormalIntegral U] (Ω : Type uGeom) [Field Ω]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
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
  intro π D
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  let g := U.fromSpecStalk (genericPoint U)
  have : IsDominant g := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
  have : IsDominant (g ≫ j) :=
    ⟨(j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j).comp
      g.denseRange j.continuous⟩
  have hgbase : (g ≫ j) ≫ c = ξ k F :=
    (Category.assoc _ _ _).trans
      (fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (j ≫ c) (genericPoint U))
  let v := P (IsLocalRing.closedPoint k)
  let A := C.presheaf.stalk v
  let : Algebra k A := stalkAlgebra c v
  let : Algebra A F := genericFieldSourceStalkAlgebra (g ≫ j) v
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (g ≫ j) v
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hlocal := firstCoverNormalizationPoint_exists_stalkPrime (𝟙 C) j Ω π
  obtain ⟨Q, hQ, hD⟩ := hlocal z v hz
  have : (show Ideal (integralClosure A Ω) from Q).IsMaximal := hQ
  have hD' : D =
      (((arithmeticFirstMk π.toMonoidHom.ker).comp
        (fieldSourceAbsoluteGaloisHom F Ω g)).toMonoidHom.comp
          (normalizationDecompositionInclusion A F Ω Q)).range := hD
  rw [hD']
  exact originalProperPointFilling_inertiaQuotient_frobenius_fixed_eq_one
    k κ c j P hP hrange F Ω g hgbase Q

omit [Fintype k] in
/-- The same proper-filling normalizer theorem on an actual point of the
original first cover, with its local normalization prime constructed internally. -/
theorem originalProperBoundaryPoint_geometric_normalizer_eq_inertia
    [Finite k] [IsNormalIntegral U] (Ω : Type uGeom) [Field Ω]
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
  exact originalProperBoundaryPoint_inertiaQuotient_frobenius_fixed_eq_one
    k κ c j P hP hrange Ω z hz 1 one_ne_zero d (hd.trans (pow_one _).symm)

end AnabelianGeometry.FiniteField
