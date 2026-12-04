/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.EtaleFundamentalGroups.Cohomology.ClosedPointConstantFilling
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.ProCGroups.Abelian.RelativeFirstFilling
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaCompact
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticNaturality
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Presentations.Profinite

/-!
# Arithmetic first-quotient filling at an actual rational point

The rational point supplies its original local residue map. The same
normalization prime supplies full inertia, its normalizing decomposition
group, and every arithmetic label. Thus the original filling homomorphism
identifies the first geometric quotient modulo that inertia image with the
filled curve's first geometric group. The equivalence retains original
representatives and intertwines every original arithmetic conjugation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.CartierBoundary
  AlgebraicGeometry.CartierBoundary
open ProCGroups.Abelian NeronModelInfra SchemeTheory
open scoped IsMulCommutative

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] normalizationInertiaImageAction

attribute [local instance] boundaryInclusionDominant

/-- The actual single-point filling equivalence preserves the original
first-quotient representatives and their arithmetic conjugations. -/
theorem exists_curvePointArithmeticFillingEquiv
    (k κ K Ω : Type) [Field k] [Field κ] [Field K] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
    [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
    [IsSepClosure K Ω] [IsSepClosed Ω]
    {X : Scheme.{0}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (c : X ⟶ Spec (.of k)) [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (p : Spec (.of k) ⟶ X) (hp : p ≫ c = 𝟙 _) :
    let D := Scheme.Hom.sectionEffectiveCartierDivisor c p hp
    let : IsIntegral (D.1.supportComplement : Scheme) := curvePointComplement_isIntegral c p hp
    ∀ (g : Spec (.of K) ⟶ D.1.supportComplement) [IsDominant g] [IsPreimmersion g],
      (g ≫ D.1.supportComplement.ι) ≫ c = ξ k K →
      let x := p (IsLocalRing.closedPoint k)
      let A := X.presheaf.stalk x
      let : Algebra k A := stalkAlgebra c x
      let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ D.1.supportComplement.ι) x
      let : IsFractionRing A K :=
        genericFieldSourceStalk_isFractionRing (g ≫ D.1.supportComplement.ι) x
      let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
      let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
      ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
        let xi := ξ K Ω ≫ g
        let π := arithmeticFundamentalGroupHom k κ (D.1.supportComplement.ι ≫ c) xi
        let πX := arithmeticFundamentalGroupHom k κ c (xi ≫ D.1.supportComplement.ι)
        let f := fundamentalGroupHom D.1.supportComplement.ι xi
        let I := (Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom
        let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
          (arithmeticFirstProjection π).toMonoidHom.ker
        ∃ e : ((arithmeticFirstProjection π).toMonoidHom.ker ⧸ J) ≃ₜ*
            (arithmeticFirstProjection πX).toMonoidHom.ker,
          (∀ (a : π₁ᵉᵗ(xi)) (ha : π a = 1),
            (e (QuotientGroup.mk' J
              ⟨arithmeticFirstMk π.toMonoidHom.ker a, ha⟩) :
                ArithmeticFirstQuotient πX.toMonoidHom.ker) =
              arithmeticFirstMk πX.toMonoidHom.ker (f a)) ∧
          (∀ (δ : π₁ᵉᵗ(xi)) (a : (arithmeticFirstProjection π).toMonoidHom.ker),
            e (QuotientGroup.mk' J (MulAut.conjNormal
              (arithmeticFirstMk π.toMonoidHom.ker δ) a)) =
              MulAut.conjNormal (arithmeticFirstMk πX.toMonoidHom.ker (f δ))
                (e (QuotientGroup.mk' J a))) := by
  intro D hIntegral g hgdom hgpre hgbase x A instkA instAK fraction instAΩ tower Q hQ xi π πX f I J
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q).IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed x
  have : IsScalarTower k A K :=
    genericFieldSourceStalk_isScalarTower (g ≫ D.1.supportComplement.ι) x c hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k K Ω, IsScalarTower.algebraMap_eq k A K,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom c p hp
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker c p hp
  have hbase : (ξ K Ω ≫ g) ≫ (D.1.supportComplement.ι ≫ c) = ξ k Ω := by
    calc
      _ = ξ K Ω ≫ ((g ≫ D.1.supportComplement.ι) ≫ c) := by
        simp only [Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun h => ξ K Ω ≫ h) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let q := fieldSourceAbsoluteGaloisHom K Ω g
  let B := (q.toMonoidHom.comp (normalizationDecompositionInclusion A K Ω Q)).range
  have hdata := normalLocal_arithmetic_decomposition_image_data k A K κ Ω Q r hr
    (D.1.supportComplement.ι ≫ c) g hbase
  have hintersection : B ⊓ π.toMonoidHom.ker = I :=
    normalLocal_arithmetic_decomposition_inf_ker_eq_inertia k A K κ Ω Q r hr
      (D.1.supportComplement.ι ≫ c) g hbase
  have hI : I ≤ π.toMonoidHom.ker := hintersection ▸ inf_le_right
  have hnormalizer : B ≤ Subgroup.normalizer I := hdata.2.1
  have hsurj : Function.Surjective (π.toMonoidHom.comp B.subtype) := by
    intro σ
    obtain ⟨δ, hδ, hlabel⟩ := hdata.2.2 σ
    exact ⟨⟨δ, hδ⟩, hlabel⟩
  have hcompact : IsCompact (I : Set π₁ᵉᵗ(xi)) := by
    change IsCompact ((Q.inertia Gal(Ω/K)).map q.toMonoidHom : Set π₁ᵉᵗ(xi))
    rw [Subgroup.coe_map]
    exact (actualNormalizationInertia_isClosed A K Ω Q).isCompact.image q.continuous_toFun
  have : CompactSpace I := isCompact_iff_compactSpace.mp hcompact
  have hf : Function.Surjective f := boundaryComplement_fundamentalGroupHom_surjective
    D (curvePointDivisor_isAmbientRegularAlongSupport c p hp) xi
  have hπ : πX.comp f = π := by
    apply DFunLike.ext
    intro a
    exact arithmeticFundamentalGroupHom_comp k κ D.1.supportComplement.ι c xi a
  have : Subsingleton (Component D) := curvePointDivisor_component_subsingleton c p hp
  have hker : f.toMonoidHom.ker = ProCGroups.Presentations.closedNormalClosure
      (I : Set π₁ᵉᵗ(xi)) :=
    boundaryFilling_ker_eq_normalClosure_of_genericSource D
      (curvePointDivisor_isAmbientRegularAlongSupport c p hp)
      (curvePointDivisorComponent c p hp) x (curvePointDivisor_componentPoint c p hp) K Ω g Q
  let e := arithmeticFirstFillingGeometricEquiv π πX f hf hπ I B hI hnormalizer hsurj hker
  refine ⟨e, ?_, ?_⟩
  · intro a ha
    rw [arithmeticFirstFillingGeometricEquiv_apply_mk]
    rfl
  · intro δ a
    exact arithmeticFirstFillingGeometricEquiv_conjugation_mk
      π πX f hf hπ I B hI hnormalizer hsurj hker δ a

end EtaleFundamentalGroups.Cohomology
