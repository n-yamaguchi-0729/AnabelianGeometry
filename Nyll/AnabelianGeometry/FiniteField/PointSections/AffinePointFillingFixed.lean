/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AnabelianGeometry.FiniteField.PointSections.AffineArithmeticFixedPoints
public import Nyll.AnabelianGeometry.FiniteField.DecompositionLiftSeparation
public import Nyll.EtaleFundamentalGroups.Cohomology.CurvePointArithmeticFilling
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Full fixed vanishing after filling the original rational point

The original filling map identifies the original first geometric group
modulo the full inertia image with the actual filled curve's first
geometric group. When that filled curve is affine, the native all-prime
Frobenius theorem proves fixed vanishing on this very inertia quotient.
The original normalization prime, generic Galois map, arithmetic label,
and representative of the quotient are retained throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian SchemeTheory AlgebraicGeometry.SmoothProperCurve NeronModelInfra
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

attribute [local instance] normalizationInertiaImageAction

private theorem boundaryInclusionDominant {X : Scheme}
    (D : X.EffectiveCartierDivisor) : IsDominant D.1.supportComplement.ι :=
  AlgebraicGeometry.Opens.isDominant_ι D.dense_supportComplement

variable {k κ F : Type} [Field k] [Fintype k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  [Field F] [Algebra κ F] [Algebra.EssFiniteType κ F] [IsCurveOver κ F]
  {C X : Scheme} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : X ⟶ C) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [QuasiCompact (i ≫ c)] [QuasiSeparated (i ≫ c)]
  [IsSeparated (i ≫ c)] [SmoothOfRelativeDimension 1 (i ≫ c)]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k κ))
local notation "Y" => (Limits.pullback b (i ≫ c) : Scheme)

variable
  [IsAffine (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [IsNormalIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [CompactSpace (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  (M : CurveModel κ F) (eC : M.C ≅ Limits.pullback c (specMap k κ))
  (heC : eC.hom ≫ Limits.pullback.snd c (specMap k κ) = M.toBase)
  (j : (Limits.pullback (specMap k κ) (i ≫ c) : Scheme) ⟶ M.C)
  [IsOpenImmersion j] (hj : DenseRange j)
  (hproj : j ≫ eC.hom ≫ Limits.pullback.fst c (specMap k κ) =
    Limits.pullback.snd (specMap k κ) (i ≫ c) ≫ i)
  (hbase : j ≫ M.toBase = Limits.pullback.fst (specMap k κ) (i ≫ c))
  (p : ℕ) [Fact p.Prime] [CharP κ p]
  (P : Spec (.of k) ⟶ X) (hP : P ≫ (i ≫ c) = 𝟙 _)
  (K Ω : Type) [Field K] [Field Ω]
  [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
  [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
  [IsSepClosure K Ω] [IsSepClosed Ω]

include heC hj hproj hbase p

/-- The full original inertia quotient has no positive-Frobenius fixed
class when filling the specified rational point leaves an affine curve.
The quotient is by the same normalization prime's full inertia image,
including wild inertia. -/
theorem affinePointFilling_frobenius_fixed_eq_one :
    let D := Scheme.Hom.sectionEffectiveCartierDivisor (i ≫ c) P hP
    let : IsIntegral (D.1.supportComplement : Scheme) :=
      curvePointComplement_isIntegral (i ≫ c) P hP
    ∀ (g : Spec (.of K) ⟶ D.1.supportComplement) [IsDominant g] [IsPreimmersion g],
      (g ≫ D.1.supportComplement.ι) ≫ (i ≫ c) = ξ k K →
      let : IsDominant D.1.supportComplement.ι := boundaryInclusionDominant D
      let v := P (IsLocalRing.closedPoint k)
      let A := X.presheaf.stalk v
      let : Algebra k A := stalkAlgebra (i ≫ c) v
      let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ D.1.supportComplement.ι) v
      let : IsFractionRing A K :=
        genericFieldSourceStalk_isFractionRing (g ≫ D.1.supportComplement.ι) v
      let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
      let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
      ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
        let xi := ξ K Ω ≫ g
        let π := arithmeticFundamentalGroupHom k κ (D.1.supportComplement.ι ≫ (i ≫ c)) xi
        let I := (Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom
        let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
          (arithmeticFirstProjection π).toMonoidHom.ker
        ∀ (n : ℕ), n ≠ 0 → ∀ (δ : π₁ᵉᵗ(xi)),
          π δ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
        ∀ a : (arithmeticFirstProjection π).toMonoidHom.ker,
          QuotientGroup.mk' J (MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker δ) a) =
            QuotientGroup.mk' J a → QuotientGroup.mk' J a = 1 := by
  intro D hIntegral g hgdom hgpre hgbase _dominant v A instkA instAK fraction instAΩ tower
    Q hQ xi π I J n hn δ hδ a ha
  obtain ⟨e, -, he⟩ := exists_curvePointArithmeticFillingEquiv k κ K Ω (i ≫ c) P hP
    g hgbase Q
  let xiX := xi ≫ D.1.supportComplement.ι
  let πX := arithmeticFundamentalGroupHom k κ (i ≫ c) xiX
  let f := fundamentalGroupHom D.1.supportComplement.ι xi
  have hxi : xiX ≫ (i ≫ c) = ξ k Ω := by
    change ((ξ K Ω ≫ g) ≫ D.1.supportComplement.ι) ≫ (i ≫ c) = _
    calc
      _ = ξ K Ω ≫ ((g ≫ D.1.supportComplement.ι) ≫ (i ≫ c)) := by
        simp only [Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun t => ξ K Ω ≫ t) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let x : Spec (.of Ω) ⟶ Y := pullback.lift
    (Spec.map (CommRingCat.ofHom (algebraMap κ Ω))) xiX
    ((fieldGeometricPoint_comp k κ Ω).trans hxi.symm)
  have hxX : x ≫ pullback.snd b (i ≫ c) = xiX := pullback.lift_snd _ _ _
  have hxK : x ≫ pullback.snd b (i ≫ c) =
      Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ (g ≫ D.1.supportComplement.ι) :=
    hxX.trans (Category.assoc _ _ _)
  have hxκ : x ≫ pullback.fst b (i ≫ c) =
      Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) := pullback.lift_fst _ _ _
  have hvanish : ∀ g₁ : ArithmeticFirstQuotient πX.toMonoidHom.ker,
      arithmeticFirstProjection πX g₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
      ∀ z : (arithmeticFirstProjection πX).toMonoidHom.ker,
        MulAut.conjNormal g₁ z = z → z = 1 := by
    let fixedAt (y : Spec (.of Ω) ⟶ X) : Prop :=
      let πy := arithmeticFundamentalGroupHom k κ (i ≫ c) y
      ∀ δ₁ : ArithmeticFirstQuotient πy.toMonoidHom.ker,
        arithmeticFirstProjection πy δ₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n →
        ∀ z : (arithmeticFirstProjection πy).toMonoidHom.ker,
          MulAut.conjNormal δ₁ z = z → z = 1
    have h : fixedAt (x ≫ pullback.snd b (i ≫ c)) :=
      affineArithmeticFirstKernel_frobenius_fixed_eq_one c i M eC heC j hj hproj hbase
        x p K (g ≫ D.1.supportComplement.ι) hxK hxκ n hn
    exact (congrArg fixedAt hxX).mp h
  have hfδ : πX (f δ) = FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n :=
    (arithmeticFundamentalGroupHom_comp k κ D.1.supportComplement.ι (i ≫ c) xi δ).trans hδ
  have hfixed :
      MulAut.conjNormal (arithmeticFirstMk πX.toMonoidHom.ker (f δ))
        (e (QuotientGroup.mk' J a)) = e (QuotientGroup.mk' J a) :=
    (he δ a).symm.trans (congrArg e ha)
  have hzero := hvanish (arithmeticFirstMk πX.toMonoidHom.ker (f δ)) hfδ
    (e (QuotientGroup.mk' J a)) hfixed
  exact e.injective (hzero.trans e.map_one.symm)

omit [Fintype k] in
/-- For the actual decomposition image of the specified original prime,
the geometric normalizer is its full inertia intersection. The needed
Frobenius element and the no-fixed-class statement are supplied by the
original rational point and the actual filled affine curve. -/
theorem affinePointFilling_geometric_normalizer_eq_inertia [Finite k] :
    let D := Scheme.Hom.sectionEffectiveCartierDivisor (i ≫ c) P hP
    let : IsIntegral (D.1.supportComplement : Scheme) :=
      curvePointComplement_isIntegral (i ≫ c) P hP
    ∀ (g : Spec (.of K) ⟶ D.1.supportComplement) [IsDominant g] [IsPreimmersion g],
      (g ≫ D.1.supportComplement.ι) ≫ (i ≫ c) = ξ k K →
      let : IsDominant D.1.supportComplement.ι := boundaryInclusionDominant D
      let v := P (IsLocalRing.closedPoint k)
      let A := X.presheaf.stalk v
      let : Algebra k A := stalkAlgebra (i ≫ c) v
      let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ D.1.supportComplement.ι) v
      let : IsFractionRing A K :=
        genericFieldSourceStalk_isFractionRing (g ≫ D.1.supportComplement.ι) v
      let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
      let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
      ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
        let xi := ξ K Ω ≫ g
        let π := arithmeticFundamentalGroupHom k κ (D.1.supportComplement.ι ≫ (i ≫ c)) xi
        let q := fieldSourceAbsoluteGaloisHom K Ω g
        let D₁ := (((arithmeticFirstMk π.toMonoidHom.ker).comp q).toMonoidHom.comp
          (normalizationDecompositionInclusion A K Ω Q)).range
        (Subgroup.normalizer D₁).subgroupOf
            (arithmeticFirstProjection π).toMonoidHom.ker =
          D₁.subgroupOf (arithmeticFirstProjection π).toMonoidHom.ker := by
  let : Fintype k := Fintype.ofFinite k
  intro D hIntegral g hgdom hgpre hgbase _dominant v A instkA instAK fraction instAΩ tower
    Q hQ xi π q D₁
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q).IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed v
  have : IsScalarTower k A K :=
    genericFieldSourceStalk_isScalarTower (g ≫ D.1.supportComplement.ι) v (i ≫ c) hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k K Ω, IsScalarTower.algebraMap_eq k A K,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom (i ≫ c) P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker (i ≫ c) P hP
  have hxi : xi ≫ (D.1.supportComplement.ι ≫ (i ≫ c)) = ξ k Ω := by
    calc
      _ = ξ K Ω ≫ ((g ≫ D.1.supportComplement.ι) ≫ (i ≫ c)) := by
        simp only [xi, Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun t => ξ K Ω ≫ t) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let A₁ := (arithmeticFirstProjection π).toMonoidHom.ker
  let I := (Q.inertia Gal(Ω/K)).map q.toMonoidHom
  let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf A₁
  have hcap : D₁ ⊓ A₁ = I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom := by
    have hnative := normalLocal_arithmetic_quotient_decomposition_inf_ker_eq_inertia
      k A K κ Ω Q r hr (D.1.supportComplement.ι ≫ (i ≫ c)) g hxi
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
  have hJ : D₁.subgroupOf A₁ = J := by
    ext a
    change (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈ D₁ ↔
      (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈
        I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom
    constructor
    · intro ha
      exact hcap ▸ (show (a : ArithmeticFirstQuotient π.toMonoidHom.ker) ∈ D₁ ⊓ A₁
        from ⟨ha, a.property⟩)
    · intro ha
      exact (hcap.symm ▸ ha).1
  obtain ⟨δ, hδ, hlabel⟩ :=
    (normalLocal_arithmetic_decomposition_image_data k A K κ Ω Q r hr
      (D.1.supportComplement.ι ≫ (i ≫ c)) g hxi).2.2
        (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  let d : D₁ := ⟨arithmeticFirstMk π.toMonoidHom.ker δ, by
    obtain ⟨d₀, hd₀⟩ := hδ
    exact ⟨d₀, congrArg (arithmeticFirstMk π.toMonoidHom.ker) hd₀⟩⟩
  apply normalizer_subgroupOf_eq_inertia_of_no_fixed A₁ D₁ d
  intro z hz
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (D₁.subgroupOf A₁) z
  change QuotientGroup.mk' (D₁.subgroupOf A₁)
    (MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker δ) a) =
      QuotientGroup.mk' (D₁.subgroupOf A₁) a at hz
  change QuotientGroup.mk' (D₁.subgroupOf A₁) a = 1
  rw [hJ] at hz ⊢
  exact affinePointFilling_frobenius_fixed_eq_one c i M eC heC j hj hproj hbase p P hP
    K Ω g hgbase Q 1 one_ne_zero δ (hlabel.trans (pow_one _).symm) a hz

end AnabelianGeometry.FiniteField
