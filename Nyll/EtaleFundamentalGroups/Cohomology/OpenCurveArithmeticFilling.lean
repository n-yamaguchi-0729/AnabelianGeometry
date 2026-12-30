/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.OpenCurvePointFilling
public import Nyll.EtaleFundamentalGroups.Cohomology.OpenImmersionPointFilling
public import Nyll.EtaleFundamentalGroups.Inertia.NormalLocalArithmeticInertiaKernel
public import Nyll.ProCGroups.Abelian.RelativeFirstFilling
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.SchemeTheory.LocalGeometry.RationalPointStalk
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaCompact
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Presentations.Profinite

/-!
# Arithmetic filling for the original open curve

The original open immersion and the original generic field source define
the filling homomorphism. Its nonabelian kernel is supplied by the actual
point-divisor comparison. The rational residue map then proves normality
of the full first-quotient inertia image. The resulting geometric quotient
equivalence retains representatives and every arithmetic conjugation.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian NeronModelInfra SchemeTheory
open scoped IsMulCommutative

namespace EtaleFundamentalGroups.Cohomology

attribute [local instance] normalizationInertiaImageAction

private local instance integralOpenDominant
    {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

/-- The original first geometric group modulo full inertia is the filled
curve's first geometric group. The original maps, rather than unspecified
isomorphic groups, occur in both comparison identities. -/
theorem exists_singlePointOpenArithmeticFillingEquiv
    (k κ K Ω : Type uGeom) [Field k] [Field κ] [Field K] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
    [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
    [IsSepClosure K Ω] [IsSepClosed Ω]
    {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (P : Spec (.of k) ⟶ X) (hP : P ≫ c = 𝟙 _)
    (j : U ⟶ X) [IsOpenImmersion j]
    (hrange : Set.range j = ({P (IsLocalRing.closedPoint k)} : Set X)ᶜ)
    (g : Spec (.of K) ⟶ U) [IsDominant g] [IsPreimmersion g]
    (hgbase : (g ≫ j) ≫ c = ξ k K) :
    let : IsDominant j :=
      ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
    let x := P (IsLocalRing.closedPoint k)
    let A := X.presheaf.stalk x
    let : Algebra k A := stalkAlgebra c x
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) x
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) x
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) xi
      let πX := arithmeticFundamentalGroupHom k κ c (xi ≫ j)
      let f := fundamentalGroupHom j xi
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
  intro hDominant x A instkA instAK fraction instAΩ tower Q hQ xi π πX f I J
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q).IsMaximal := hQ
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed x
  have : IsScalarTower k A K := genericFieldSourceStalk_isScalarTower (g ≫ j) x c hgbase
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq k K Ω, IsScalarTower.algebraMap_eq k A K,
      ← RingHom.comp_assoc]
    rfl
  let r : A →ₐ[k] k := Scheme.rationalPointStalkAlgHom c P hP
  have hr : RingHom.ker r.toRingHom = IsLocalRing.maximalIdeal A :=
    Scheme.rationalPointStalkAlgHom_ker c P hP
  have hbase : xi ≫ (j ≫ c) = ξ k Ω := by
    calc
      _ = ξ K Ω ≫ ((g ≫ j) ≫ c) := by simp only [xi, Category.assoc]
      _ = ξ K Ω ≫ ξ k K := congrArg (fun h => ξ K Ω ≫ h) hgbase
      _ = ξ k Ω := fieldGeometricPoint_comp k K Ω
  let q := fieldSourceAbsoluteGaloisHom K Ω g
  let B := (q.toMonoidHom.comp (normalizationDecompositionInclusion A K Ω Q)).range
  have hdata := normalLocal_arithmetic_decomposition_image_data k A K κ Ω Q r hr
    (j ≫ c) g hbase
  have hintersection : B ⊓ π.toMonoidHom.ker = I :=
    normalLocal_arithmetic_decomposition_inf_ker_eq_inertia k A K κ Ω Q r hr
      (j ≫ c) g hbase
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
  have hf : Function.Surjective f := fundamentalGroupHom_surjective_of_isOpenImmersion j xi
  have hπ : πX.comp f = π := by
    apply DFunLike.ext
    intro a
    exact arithmeticFundamentalGroupHom_comp k κ j c xi a
  have hker : f.toMonoidHom.ker =
      ProCGroups.Presentations.closedNormalClosure (I : Set π₁ᵉᵗ(xi)) :=
    singlePointOpenFilling_ker_eq_normalClosure c P hP j hrange K Ω g Q
  let e := arithmeticFirstFillingGeometricEquiv π πX f hf hπ I B hI hnormalizer hsurj hker
  refine ⟨e, ?_, ?_⟩
  · intro a ha
    rw [arithmeticFirstFillingGeometricEquiv_apply_mk]
    rfl
  · intro δ a
    exact arithmeticFirstFillingGeometricEquiv_conjugation_mk
      π πX f hf hπ I B hI hnormalizer hsurj hker δ a

/-- For an arbitrary original open curve, the intermediate one-point
filling and its full inertia comparison are supplied without a puncture
model assumption. The arithmetic group on the source is the original one. -/
theorem exists_openCurvePointArithmeticFillingEquiv
    (k κ K Ω : Type uGeom) [Field k] [Field κ] [Field K] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
    [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
    [IsSepClosure K Ω] [IsSepClosed Ω]
    {C U : Scheme.{uGeom}} [IsIntegral C] [IsNormalIntegral C]
    [IsLocallyNoetherian C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [QuasiCompact c] [IsSeparated c]
    [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    (P : Spec (.of k) ⟶ C) (hP : P ≫ c = 𝟙 _)
    (hboundary : P (IsLocalRing.closedPoint k) ∉ Set.range j)
    (g : Spec (.of K) ⟶ U) [IsDominant g] [IsPreimmersion g]
    (hgbase : (g ≫ j) ≫ c = ξ k K) :
    let V := openCurvePointFillingOpen c j (P (IsLocalRing.closedPoint k))
    let : SmoothOfRelativeDimension 1 (V.ι ≫ c) :=
      smoothOfRelativeDimension_comp 0 1 V.ι c
    let i := openCurvePointFillingInclusion c j (P (IsLocalRing.closedPoint k))
    let : IsDominant i :=
      ⟨i.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace i⟩
    let p := openCurvePointFillingSection c j P
    let x := p (IsLocalRing.closedPoint k)
    let A := (V : Scheme.{uGeom}).presheaf.stalk x
    let : Algebra k A := stalkAlgebra (V.ι ≫ c) x
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ i) x
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ i) x
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      let xi := ξ K Ω ≫ g
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) xi
      let πV := arithmeticFundamentalGroupHom k κ (V.ι ≫ c) (xi ≫ i)
      let f := fundamentalGroupHom i xi
      let I := (Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom
      let J := (I.map (arithmeticFirstMk π.toMonoidHom.ker).toMonoidHom).subgroupOf
        (arithmeticFirstProjection π).toMonoidHom.ker
      ∃ e : ((arithmeticFirstProjection π).toMonoidHom.ker ⧸ J) ≃ₜ*
          (arithmeticFirstProjection πV).toMonoidHom.ker,
        (∀ (a : π₁ᵉᵗ(xi)) (ha : π a = 1),
          (e (QuotientGroup.mk' J
            ⟨arithmeticFirstMk π.toMonoidHom.ker a, ha⟩) :
              ArithmeticFirstQuotient πV.toMonoidHom.ker) =
            arithmeticFirstMk πV.toMonoidHom.ker (f a)) ∧
        (∀ (δ : π₁ᵉᵗ(xi)) (a : (arithmeticFirstProjection π).toMonoidHom.ker),
          e (QuotientGroup.mk' J (MulAut.conjNormal
            (arithmeticFirstMk π.toMonoidHom.ker δ) a)) =
            MulAut.conjNormal (arithmeticFirstMk πV.toMonoidHom.ker (f δ))
              (e (QuotientGroup.mk' J a))) := by
  intro V hSmooth i hDominant p x A instkA instAK fraction instAΩ tower Q hQ xi π πV f I J
  have hstruct : i ≫ (V.ι ≫ c) = j ≫ c := by
    rw [← Category.assoc, openCurvePointFillingInclusion_comp]
  have hg : (g ≫ i) ≫ (V.ι ≫ c) = ξ k K := by
    rw [Category.assoc, hstruct, ← Category.assoc]
    exact hgbase
  have hπ : arithmeticFundamentalGroupHom k κ (i ≫ (V.ι ≫ c)) xi = π :=
    congrArg (fun d : U ⟶ Spec (.of k) => arithmeticFundamentalGroupHom k κ d xi) hstruct
  let result (ρ : π₁ᵉᵗ(xi) →ₜ* Gal(κ/k)) : Prop :=
    let Jρ := (I.map (arithmeticFirstMk ρ.toMonoidHom.ker).toMonoidHom).subgroupOf
      (arithmeticFirstProjection ρ).toMonoidHom.ker
    ∃ e : ((arithmeticFirstProjection ρ).toMonoidHom.ker ⧸ Jρ) ≃ₜ*
        (arithmeticFirstProjection πV).toMonoidHom.ker,
      (∀ (a : π₁ᵉᵗ(xi)) (ha : ρ a = 1),
        (e (QuotientGroup.mk' Jρ
          ⟨arithmeticFirstMk ρ.toMonoidHom.ker a, ha⟩) :
            ArithmeticFirstQuotient πV.toMonoidHom.ker) =
          arithmeticFirstMk πV.toMonoidHom.ker (f a)) ∧
      (∀ (δ : π₁ᵉᵗ(xi)) (a : (arithmeticFirstProjection ρ).toMonoidHom.ker),
        e (QuotientGroup.mk' Jρ (MulAut.conjNormal
          (arithmeticFirstMk ρ.toMonoidHom.ker δ) a)) =
          MulAut.conjNormal (arithmeticFirstMk πV.toMonoidHom.ker (f δ))
            (e (QuotientGroup.mk' Jρ a)))
  have h : result (arithmeticFundamentalGroupHom k κ (i ≫ (V.ι ≫ c)) xi) :=
    exists_singlePointOpenArithmeticFillingEquiv k κ K Ω (V.ι ≫ c) p
      (openCurvePointFillingSection_structure c j P hP) i
      (openCurvePointFillingInclusion_range c j P hboundary) g hg Q
  exact Eq.mp (congrArg result hπ) h

end EtaleFundamentalGroups.Cohomology
