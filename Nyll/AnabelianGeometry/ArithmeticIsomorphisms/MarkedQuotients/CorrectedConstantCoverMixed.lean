/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFundamentalGroup
public import Nyll.ProCGroups.Abelian.ArithmeticRestrictionQuotients
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionRestrictionTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticConstantFieldStrictTransport
public import Nyll.ProCGroups.Topologies.ClosedNormalGeneratorRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalBoundarySourcePlaceInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ChosenExtendingInertiaProjection
public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverWildInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.ConstantCoverInertiaStabilizer
public import Nyll.EtaleFundamentalGroups.Inertia.ChosenExtendingWildInertiaProjection
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildImageNormal
public import Nyll.EtaleFundamentalGroups.Tame.WildKernelComparison
public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.EtaleFundamentalGroups.Inertia.SameConnectedCoverImage
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildSubgroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildQuotient
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticConstantFieldCoverGroupTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.EtaleFundamentalGroups.Inertia.PlaceNormalizationInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertia
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Topology.Separation.Hausdorff
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalKernelLocalRings

/-!
# Actual constant-cover mixed quotients over a general base field

The existing pointed constant-cover identification works over every field. Its arithmetic
labels differ from literal restriction by the already computed field-comparison conjugator.
An element in the actual arithmetic preimage removes this discrepancy. The corrected
comparison then restricts the original marked mixed isomorphism to the same actual finite
constant covers. The finite-field proof is reused for the quotient presentation;
commutativity of the absolute Galois group is replaced by this explicit correction.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

section OneCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (z : κ), a σ z = (σ : Gal(κ/k)) z)

local notation "π" => arithmeticFundamentalGroupHom k κ f x
local notation "xE" => arithmeticConstantFieldLift k E κ f x
local notation "fE" => Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f
local notation "πE" => arithmeticFundamentalGroupHom E κ fE xE
local notation "H" => arithmeticPreimage π G
local notation "q" => reparametrizedArithmetic π G a
local notation "α" => constantCoverGroupEquivArithmeticPreimage k κ E f x G hfix

include hfix ha in
/-- The actual preimage contains an explicit correction making the constant
cover's arithmetic marking equal to literal restriction over E. -/
theorem exists_constantCover_group_innerCorrection :
    ∃ c : H, q c = arithmeticConstantFieldComparisonOverE k E κ f x ∧
      ∀ γ, q (innerCorrectedGroupEquiv α c γ) = πE γ := by
  let d := arithmeticConstantFieldComparisonOverE k E κ f x
  have hlabel (γ : π₁ᵉᵗ(xE)) : πE γ = d * q (α γ) * d⁻¹ := by
    apply AlgEquiv.restrictScalars_injective k
    change (πE γ).restrictScalars k =
      d.restrictScalars k * (q (α γ)).restrictScalars k * (d.restrictScalars k)⁻¹
    rw [arithmeticConstantFieldComparisonOverE_restrictScalars]
    have ha' : (q (α γ)).restrictScalars k = π (α γ : π₁ᵉᵗ(x)) :=
      AlgEquiv.ext (ha (restrictedArithmetic π G (α γ)))
    rw [ha', constantCoverGroupEquivArithmeticPreimage_coe]
    rw [arithmeticFundamentalGroupHom_pointed_comp]
    exact (arithmeticConstantFieldLift_qE_comparison k E κ f x γ).1
  have hq : Function.Surjective q := by
    intro σ
    obtain ⟨g, hg⟩ := arithmeticFundamentalGroupHom_surjective k κ f x (a.symm σ).val
    have hgH : g ∈ H := by
      change π g ∈ G
      rw [hg]
      exact (a.symm σ).property
    refine ⟨⟨g, hgH⟩, ?_⟩
    change a ⟨π g, hgH⟩ = σ
    have heq : (⟨π g, hgH⟩ : G) = a.symm σ := Subtype.ext hg
    rw [heq, a.apply_symm_apply]
  have hconj (γ : π₁ᵉᵗ(xE)) : q (α γ) = d⁻¹ * πE γ * (d⁻¹)⁻¹ := by
    rw [hlabel, inv_inv]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  obtain ⟨c, hc, hstrict⟩ := exists_innerCorrection_strict_quotient α
    (πE).toMonoidHom (q).toMonoidHom hq d⁻¹ hconj
  have hc' : q c = d := by
    change q c = (d⁻¹)⁻¹ at hc
    exact hc.trans (inv_inv d)
  exact ⟨c, hc', hstrict⟩

include hfix ha in
/-- The actual finite constant cover has the mixed quotient of the original
arithmetic inverse image, after the computed inner correction. -/
theorem exists_constantCover_mixedEquiv_over_base (sigma : Set ℕ) :
    let : T1Space Gal(κ/E) :=
      @T2Space.t1Space Gal(κ/E) (krullTopology E κ)
        (krullTopology_t2 (K := E) (L := κ))
    ∃ b : ArithmeticQuotient sigma (πE).toMonoidHom.ker ≃ₜ*
        arithmeticPreimage (arithmeticProjection sigma π) G,
      ∀ z, reparametrizedArithmetic (arithmeticProjection sigma π) G a (b z) =
        arithmeticProjection sigma πE z := by
  intro hT1
  obtain ⟨c, _, hc⟩ := exists_constantCover_group_innerCorrection k κ E f x G hfix a ha
  let β := innerCorrectedGroupEquiv α c
  let htop : IsTopologicalGroup π₁ᵉᵗ(xE) :=
    Topology.IsInducing.isTopologicalGroup α (α).toHomeomorph.isInducing
  let hcompact : CompactSpace (πE).toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker πE
  let K := (π).toMonoidHom.ker.subgroupOf (H).toSubgroup
  have hle : (π).toMonoidHom.ker ≤ (H).toSubgroup := by
    intro γ hγ
    change π γ ∈ G
    rw [show π γ = 1 from hγ]
    exact G.one_mem
  let hcompactK : CompactSpace K :=
    (Subgroup.subgroupOfContinuousMulEquivOfLe hle).symm.toHomeomorph.compactSpace
  have hK : (πE).toMonoidHom.ker.map β.toMonoidHom = K := by
    ext y
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      have hz : q (β γ) = 1 := (hc γ).trans hγ
      have hr : restrictedArithmetic π G (β γ) = 1 :=
        a.injective (hz.trans a.map_one.symm)
      exact congrArg Subtype.val hr
    · intro hy
      refine ⟨β.symm y, ?_, β.apply_symm_apply y⟩
      have hz : restrictedArithmetic π G y = 1 := Subtype.ext hy
      calc
        πE (β.symm y) = q (β (β.symm y)) := (hc (β.symm y)).symm
        _ = q y := congrArg q (β.apply_symm_apply y)
        _ = 1 := (congrArg a hz).trans a.map_one
  let hnormal : (πE).toMonoidHom.ker.Normal := MonoidHom.normal_ker (πE).toMonoidHom
  let hnormalK : K.Normal :=
    (MonoidHom.normal_ker (π).toMonoidHom).subgroupOf (H).toSubgroup
  let hnormalMixed : (arithmeticKernel sigma (πE).toMonoidHom.ker).Normal :=
    @arithmeticKernel_normal sigma π₁ᵉᵗ(xE) inferInstance inferInstance htop
      (πE).toMonoidHom.ker hnormal hcompact
  let gMixed : Group (ArithmeticQuotient sigma (πE).toMonoidHom.ker) :=
    @QuotientGroup.Quotient.group π₁ᵉᵗ(xE) inferInstance
      (arithmeticKernel sigma (πE).toMonoidHom.ker) hnormalMixed
  let b₀ : ArithmeticQuotient sigma (πE).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma K :=
    @arithmeticCongr π₁ᵉᵗ(xE) H inferInstance inferInstance htop
      inferInstance inferInstance (arithmeticPreimage_isTopologicalGroup π G)
      sigma (πE).toMonoidHom.ker K hcompact hcompactK β hK hnormal hnormalK
  let b := @ContinuousMulEquiv.trans
    (ArithmeticQuotient sigma (πE).toMonoidHom.ker)
    (ArithmeticQuotient sigma K) inferInstance inferInstance gMixed.toMul inferInstance
    (arithmeticPreimage (arithmeticProjection sigma π) G) inferInstance inferInstance
    b₀ (arithmeticRestrictionEquiv π G sigma)
  refine ⟨b, ?_⟩
  intro z
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma (πE).toMonoidHom.ker) z
  exact hc γ

end OneCurve

section TwoCurves

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X₁ X₂ : Scheme.{u}} [ConnectedSpace X₁] [ConnectedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
  [GeometricallyConnected f₁] [GeometricallyConnected f₂]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (z : κ), a σ z = (σ : Gal(κ/k)) z)
  (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ x₂
local notation "πE₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁)
  (arithmeticConstantFieldLift k E κ f₁ x₁)
local notation "πE₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂)
  (arithmeticConstantFieldLift k E κ f₂ x₂)

include hfix ha in
/-- The given marked mixed isomorphism induces a marked mixed isomorphism
on the actual common finite constant covers over every base field. -/
theorem exists_constantCover_markedMixedEquiv
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    let : T1Space Gal(κ/E) :=
      @T2Space.t1Space Gal(κ/E) (krullTopology E κ)
        (krullTopology_t2 (K := E) (L := κ))
    ∃ eE : ArithmeticQuotient sigma (πE₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (πE₂).toMonoidHom.ker,
      ∀ z, arithmeticProjection sigma πE₂ (eE z) = arithmeticProjection sigma πE₁ z := by
  intro hT1
  obtain ⟨b₁, hb₁⟩ :=
    exists_constantCover_mixedEquiv_over_base k κ E f₁ x₁ G hfix a ha sigma
  obtain ⟨b₂, hb₂⟩ :=
    exists_constantCover_mixedEquiv_over_base k κ E f₂ x₂ G hfix a ha sigma
  let R := arithmeticPreimageEquiv e he G
  let b₂inv := @ContinuousMulEquiv.symm _ _ (_) (_) (_) (_) b₂
  let R₂ := @ContinuousMulEquiv.trans _ _ (_) (_) (_) (_) _ (_) (_) R b₂inv
  let eE := @ContinuousMulEquiv.trans _ _ (_) (_) (_) (_) _ (_) (_) b₁ R₂
  refine ⟨eE, ?_⟩
  intro z
  have hval : b₂ (eE z) = R (b₁ z) :=
    @ContinuousMulEquiv.apply_symm_apply _ _ (_) (_) (_) (_) b₂ (R (b₁ z))
  have h₂ := hb₂ (eE z)
  have h₁ := hb₁ z
  have hR := arithmeticPreimageEquiv_reparametrizedArithmetic e he G a (b₁ z)
  rw [hval] at h₂
  exact h₂.symm.trans (hR.trans h₁)

end TwoCurves

end AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory
open AnabelianGeometry.WeightFiltration Inertia

attribute [local instance]
  Inertia.normalizationCommAlgGaloisAction
  Inertia.placeBaseAmbientAlgebra Inertia.placeBaseAmbientTower
  Inertia.extendingPlaceAmbientAlgebra Inertia.extendingPlaceAmbientTower
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

private theorem constantCover_wildKer_le
    (k κ : Type u) [Field k] [PerfectField k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (r : ℕ) [Fact r.Prime] [CharP k r]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    [IsProper c] [GeometricallyConnected c]
    (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (E : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω] :
    let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
    let _ : IsConnected W := constantBaseChangeCover_isConnected k E (j ≫ c)
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let w := arithmeticConstantFieldFiberPoint k E κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let β := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let _ : Algebra W.left.functionField Ω := β.toRingHom.toAlgebra
    let ηE := W.left.genericExtensionMorphism Ω
    let i₀ := pointedFundamentalGroupHom W.hom ηE (U.genericExtensionMorphism Ω)
      (finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g)
    let Y := constantBaseChangeCompactification k E c
    let _ : IsIntegral Y := constantBaseChangeCompactification_isIntegral k E c
    let b : Y ⟶ X := ((pullback c).obj (originalConstantFieldCover k E)).hom
    let _ : IsFiniteEtale b := ((pullback c).obj (originalConstantFieldCover k E)).prop
    let cY := b ≫ c
    let _ : SmoothOfRelativeDimension 1 cY :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (b ≫ c))
    (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker.comap
        i₀.toMonoidHom ≤
      (tameProjection cY (constantBaseChangeOpen k E c j) ηE).toMonoidHom.ker := by
  intro W hConnected hIntegral algKL w g β algLΩ ηE i₀ Y intY b finiteB cY smoothY
  let K := U.functionField
  let L := W.left.functionField
  let : Algebra k K := (baseToFunctionField (j ≫ c)).toAlgebra
  have : FiniteDimensional K L :=
    finiteDimensional_functionField_of_finiteEtale_isConnected W
  have : Algebra.IsSeparable K L :=
    isSeparable_functionField_of_finiteEtale_isConnected W
  have : IsScalarTower K L Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    ext z
    exact (β.commutes z).symm
  have : IsSepClosure L Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  let pK := U.fromSpecStalk (genericPoint U)
  let pL := W.left.fromSpecStalk (genericPoint W.left)
  have hpoint : ηE ≫ W.hom = U.genericExtensionMorphism Ω :=
    finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
  let jY : W.left ⟶ Y := constantBaseChangeOpen k E c j
  have : IsProper cY := inferInstanceAs (IsProper (b ≫ c))
  have : QuasiCompact pK :=
    ⟨fun V _ _ => (Set.toFinite (pK ⁻¹' V)).isCompact⟩
  have hpK : pK ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    fromSpecStalk_genericPoint_comp_base (j ≫ c)
  have hsource : pL ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ pK :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk (X := U) (Y := W.left) W.hom
      (finiteEtale_hom_denseRange_of_isConnected W)).symm
  have hcart : IsPullback jY W.hom b j :=
    coefficientBaseChange_isPullback (originalConstantFieldCover k E).hom c j
  have hopen : jY ≫ cY = W.hom ≫ (j ≫ c) := by
    change jY ≫ (b ≫ c) = _
    rw [← Category.assoc, hcart.w, Category.assoc]
  have hpL : pL ≫ (jY ≫ cY) = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [hopen, ← Category.assoc, hsource, Category.assoc, hpK, ← Spec.map_comp]
    rfl
  let q := tameProjection (X := Y) (U := W.left) cY jY ηE
  rw [tameProjection_ker_of_sepClosure c j r Ω]
  change (boundaryWildKernel k K Ω c j pK).comap i₀.toMonoidHom ≤ q.toMonoidHom.ker
  apply closedNormalClosure_comap_le_ker_of_conjugates i₀
    (pointedFundamentalGroupHom_injective W ηE (U.genericExtensionMorphism Ω) hpoint) q
  intro a s hs
  obtain ⟨x, hx, hb, hs⟩ := hs
  have hle : normalizationWildImageAt k K Ω c j pK x hx ≤
      q.toMonoidHom.ker.map i₀.toMonoidHom := by
    let xc : closedPoints X := ⟨x, mem_closedPoints_iff.mpr hx⟩
    let v := closedPointSourcePlace c (pK ≫ j) ((Category.assoc pK j c).trans hpK) xc
    rw [normalizationWildImageAt_eq_iSup_sourcePlaceWild
      c j ((Category.assoc pK j c).trans hpK) r (Ω := Ω) xc]
    apply iSup_le
    intro Qv
    have : Qv.asIdeal.IsMaximal := Qv.isMaximal
    let Q : Ideal (integralClosure v.toValuationSubring Ω) := Qv.asIdeal
    have : Q.IsMaximal := Qv.isMaximal
    have hfull : genericPlaceInertia U v Q ≤ i₀.toMonoidHom.range := by
      have h := genericPlaceInertia_le_constantCover_stabilizer
        k E κ (j ≫ c) hpK Ω v Q
      exact h.trans (connectedCover_sameGenericLift_range Ω W w).ge
    obtain ⟨v', Q', hQ', hlift⟩ :=
      connectedCover_exists_actualPlaceWild_image Ω r v Q W w hfull
    have : Q'.IsMaximal := hQ'
    obtain ⟨hrestrict, hw⟩ := hlift
    have hv : v ∈ genericSourceBoundaryPlaces c j pK hpK :=
      (genericSourcePlaceEquiv_mem_boundary_iff c j pK hpK xc).mpr hb
    have hv' : v' ∈ genericSourceBoundaryPlaces cY jY pL hpL := by
      apply (genericSourceBoundaryPlaces_restrict_pullback
        c cY j jY pK hpK pL hpL b W.hom hcart hsource v').mpr
      have hforget : v'.forgetConstants (K := k) = v' := Place.ext rfl
      rw [hforget, hrestrict]
      exact hv
    obtain ⟨y, rfl⟩ := (genericSourcePlaceEquiv cY jY pL hpL).surjective v'
    have hyb : y.val ∉ Set.range jY :=
      (genericSourcePlaceEquiv_mem_boundary_iff cY jY pL hpL y).mp hv'
    let JY : Subgroup π₁ᵉᵗ(ηE) :=
      (actualNormalizationWildSubgroup
        (genericSourcePlaceEquiv cY jY pL hpL y).toValuationSubring L Ω Q').map
        ((fieldSourceAbsoluteGaloisHom L Ω pL).toMonoidHom.comp
          (actualNormalizationInertiaInclusion
            (genericSourcePlaceEquiv cY jY pL hpL y).toValuationSubring L Ω Q').hom')
    have hJY : JY ≤ normalizationWildImageAt k L Ω cY jY pL y.val
        (mem_closedPoints_iff.mp y.property) := by
      rw [normalizationWildImageAt_eq_iSup_sourcePlaceWild
        cY jY ((Category.assoc pL jY cY).trans hpL) r (Ω := Ω) y]
      apply le_iSup_of_le (α := Subgroup π₁ᵉᵗ(ηE))
        (⟨Q', hQ'⟩ : MaximalSpectrum (normalizationCommAlgCat
          (genericSourcePlaceEquiv cY jY pL hpL y).toValuationSubring Ω))
      exact le_rfl
    have hkill : JY ≤ q.toMonoidHom.ker := by
      change JY ≤ (tameProjection cY jY (W.left.genericExtensionMorphism Ω)).toMonoidHom.ker
      rw [tameProjection_ker_of_sepClosure cY jY r Ω]
      intro z hz
      exact Stacks.FundamentalGroup.subset_normalClosure_topologicalClosure
        (boundaryWildGenerators k L Ω cY jY pL)
        ⟨y.val, mem_closedPoints_iff.mp y.property, hyb, hJY hz⟩
    have hbound : JY.map i₀.toMonoidHom ≤ q.toMonoidHom.ker.map i₀.toMonoidHom :=
      Subgroup.map_mono hkill
    exact hw ▸ hbound
  exact hle ((normalizationWildImageAt_normal k K Ω c j pK r x hx).conj_mem s hs a)

private theorem constantCover_wildKer_ge
    (k κ : Type u) [Field k] [PerfectField k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (r : ℕ) [Fact r.Prime] [CharP k r]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    [IsProper c] [GeometricallyConnected c]
    (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (E : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω] :
    let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
    let _ : IsConnected W := constantBaseChangeCover_isConnected k E (j ≫ c)
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let w := arithmeticConstantFieldFiberPoint k E κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let β := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let _ : Algebra W.left.functionField Ω := β.toRingHom.toAlgebra
    let ηE := W.left.genericExtensionMorphism Ω
    let i₀ := pointedFundamentalGroupHom W.hom ηE (U.genericExtensionMorphism Ω)
      (finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g)
    let Y := constantBaseChangeCompactification k E c
    let _ : IsIntegral Y := constantBaseChangeCompactification_isIntegral k E c
    let b : Y ⟶ X := ((pullback c).obj (originalConstantFieldCover k E)).hom
    let _ : IsFiniteEtale b := ((pullback c).obj (originalConstantFieldCover k E)).prop
    let cY := b ≫ c
    let _ : SmoothOfRelativeDimension 1 cY :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (b ≫ c))
    (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker.comap
        i₀.toMonoidHom ≥
      (tameProjection cY (constantBaseChangeOpen k E c j) ηE).toMonoidHom.ker := by
  intro W hConnected hIntegral algKL w g β algLΩ ηE i₀ Y intY b finiteB cY smoothY
  let K := U.functionField
  let L := W.left.functionField
  let : Algebra k K := (baseToFunctionField (j ≫ c)).toAlgebra
  have : FiniteDimensional K L :=
    finiteDimensional_functionField_of_finiteEtale_isConnected W
  have : Algebra.IsSeparable K L :=
    isSeparable_functionField_of_finiteEtale_isConnected W
  have : IsScalarTower K L Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    ext z
    exact (β.commutes z).symm
  have : IsSepClosure L Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  let pK := U.fromSpecStalk (genericPoint U)
  let pL := W.left.fromSpecStalk (genericPoint W.left)
  let jY : W.left ⟶ Y := constantBaseChangeOpen k E c j
  have : IsProper cY := inferInstanceAs (IsProper (b ≫ c))
  have : QuasiCompact pK :=
    ⟨fun V _ _ => (Set.toFinite (pK ⁻¹' V)).isCompact⟩
  have hpK : pK ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
    fromSpecStalk_genericPoint_comp_base (j ≫ c)
  have hsource : pL ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ pK :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk (X := U) (Y := W.left) W.hom
      (finiteEtale_hom_denseRange_of_isConnected W)).symm
  have hcart : IsPullback jY W.hom b j :=
    coefficientBaseChange_isPullback (originalConstantFieldCover k E).hom c j
  have hopen : jY ≫ cY = W.hom ≫ (j ≫ c) := by
    change jY ≫ (b ≫ c) = _
    rw [← Category.assoc, hcart.w, Category.assoc]
  have hpL : pL ≫ (jY ≫ cY) = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [hopen, ← Category.assoc, hsource, Category.assoc, hpK, ← Spec.map_comp]
    rfl
  change (tameProjection cY jY (W.left.genericExtensionMorphism Ω)).toMonoidHom.ker ≤
    (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker.comap i₀.toMonoidHom
  rw [tameProjection_ker_of_sepClosure cY jY r Ω]
  let f := (tameProjection c j (U.genericExtensionMorphism Ω)).comp i₀
  change boundaryWildKernel k L Ω cY jY pL ≤ f.toMonoidHom.ker
  apply (boundaryWildKernel_le_ker_iff k L Ω cY jY pL f).mpr
  intro y hy hyb z hz
  have hle : normalizationWildImageAt k L Ω cY jY pL y hy ≤ f.toMonoidHom.ker := by
    let yc : closedPoints Y := ⟨y, mem_closedPoints_iff.mpr hy⟩
    let vY := closedPointSourcePlace cY (pL ≫ jY)
      ((Category.assoc pL jY cY).trans hpL) yc
    rw [normalizationWildImageAt_eq_iSup_sourcePlaceWild
      cY jY ((Category.assoc pL jY cY).trans hpL) r (Ω := Ω) yc]
    apply iSup_le
    intro QY
    have : QY.asIdeal.IsMaximal := QY.isMaximal
    have hvY : vY ∈ genericSourceBoundaryPlaces cY jY pL hpL :=
      (genericSourcePlaceEquiv_mem_boundary_iff cY jY pL hpL yc).mpr hyb
    obtain ⟨x, hxv⟩ := (genericSourcePlaceEquiv c j pK hpK).surjective (vY.restrict K)
    let v := closedPointSourcePlace c (pK ≫ j) ((Category.assoc pK j c).trans hpK) x
    have hrestrict : vY.restrict K = v := hxv.symm
    have hv : v ∈ genericSourceBoundaryPlaces c j pK hpK := by
      have h := (genericSourceBoundaryPlaces_restrict_pullback
        c cY j jY pK hpK pL hpL b W.hom hcart hsource vY).mp hvY
      have hforget : vY.forgetConstants (K := k) = vY := Place.ext rfl
      rw [hforget, hrestrict] at h
      exact h
    have hxb : x.val ∉ Set.range j :=
      (genericSourcePlaceEquiv_mem_boundary_iff c j pK hpK x).mp hv
    have : Nontrivial (normalizationCommAlgCat v.toValuationSubring Ω) := by
      change Nontrivial (integralClosure v.toValuationSubring Ω)
      infer_instance
    obtain ⟨Qv, hQv⟩ := Ideal.exists_maximal (normalizationCommAlgCat v.toValuationSubring Ω)
    have : Qv.IsMaximal := hQv
    let Q₀ : Ideal (integralClosure v.toValuationSubring Ω) := Qv
    have : Q₀.IsMaximal := hQv
    let R₀ : Ideal (integralClosure vY.toValuationSubring Ω) := QY.asIdeal
    have hR₀ : R₀.IsMaximal := QY.isMaximal
    have hchosen := connectedCover_chosenExtendingPlaceWild_projection
      Ω r v Q₀ W w vY hrestrict R₀ hR₀
    obtain ⟨a, hproj⟩ := hchosen
    let JX : Subgroup π₁ᵉᵗ(U.genericExtensionMorphism Ω) :=
      (actualNormalizationWildSubgroup v.toValuationSubring K Ω Qv).map
        ((fieldSourceAbsoluteGaloisHom K Ω pK).toMonoidHom.comp
          (actualNormalizationInertiaInclusion v.toValuationSubring K Ω Qv).hom')
    have hJX : JX ≤ normalizationWildImageAt k K Ω c j pK x.val
        (mem_closedPoints_iff.mp x.property) := by
      rw [normalizationWildImageAt_eq_iSup_sourcePlaceWild
        c j ((Category.assoc pK j c).trans hpK) r (Ω := Ω) x]
      apply le_iSup_of_le (α := Subgroup π₁ᵉᵗ(U.genericExtensionMorphism Ω))
        (⟨Qv, hQv⟩ : MaximalSpectrum (normalizationCommAlgCat v.toValuationSubring Ω))
      exact le_rfl
    have hkill : JX ≤
        (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker := by
      have hboundary := (tameProjection_ker_of_sepClosure c j r Ω).ge
      intro t ht
      exact (boundaryWildKernel_le_ker_iff k K Ω c j pK
        (tameProjection c j (U.genericExtensionMorphism Ω))).mp hboundary
          x.val (mem_closedPoints_iff.mp x.property) hxb t (hJX ht)
    intro t ht
    change i₀ t ∈ (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker
    obtain ⟨s, hs, hst⟩ := hproj ⟨t, ht, rfl⟩
    exact hst ▸ (MonoidHom.normal_ker
      (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom).conj_mem
        s (hkill hs) a
  exact hle hz

/-- The native tame kernel of the actual finite constant cover is the
restriction of the original tame kernel at the original arithmetic lift.
Actual place restriction, wild-image comparison, and the boundary pullback
supply both inclusions before passing to the closed normal kernels. -/
theorem constantCover_tameProjection_ker
    (k κ : Type u) [Field k] [PerfectField k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (r : ℕ) [Fact r.Prime] [CharP k r]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    [IsProper c] [GeometricallyConnected c]
    (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (E : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω] :
    let : SmoothOfRelativeDimension 1
        (constantBaseChangeCompactificationStructure k E c) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
        (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom c).flip
        (inferInstance : SmoothOfRelativeDimension 1 c)
    let W := (pullback (j ≫ c)).obj (originalConstantFieldCover k E)
    let _ : IsConnected W := constantBaseChangeCover_isConnected k E (j ≫ c)
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let xE := arithmeticConstantFieldLift k E κ (j ≫ c) (U.genericExtensionMorphism Ω)
    let i := pointedFundamentalGroupHom W.hom xE (U.genericExtensionMorphism Ω)
      (arithmeticConstantFieldLift_comp k E κ (j ≫ c) (U.genericExtensionMorphism Ω))
    (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker.comap
        i.toMonoidHom =
      (tameProjection (constantBaseChangeCompactificationStructure k E c)
        (constantBaseChangeOpen k E c j) xE).toMonoidHom.ker := by
  intro hSmooth W hConnected hIntegral xE i
  let K := U.functionField
  let L := W.left.functionField
  let : Algebra k K := (baseToFunctionField (j ≫ c)).toAlgebra
  let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
  have : FiniteDimensional K L :=
    finiteDimensional_functionField_of_finiteEtale_isConnected W
  have : Algebra.IsSeparable K L :=
    isSeparable_functionField_of_finiteEtale_isConnected W
  let w := arithmeticConstantFieldFiberPoint k E κ (j ≫ c) (U.genericExtensionMorphism Ω)
  let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
  let β := finiteEtaleGenericHomFunctionFieldAlgHom W g
  let : Algebra L Ω := β.toRingHom.toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algHom β
  have : IsSepClosure L Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
  let pL := W.left.fromSpecStalk (genericPoint W.left)
  let ηE := ξ L Ω ≫ pL
  have hpoint : ηE ≫ W.hom = U.genericExtensionMorphism Ω :=
    finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
  let i₀ := pointedFundamentalGroupHom W.hom ηE (U.genericExtensionMorphism Ω) hpoint
  have hg : g = Over.homMk xE
      (arithmeticConstantFieldLift_comp k E κ (j ≫ c) (U.genericExtensionMorphism Ω)) := by
    apply (fiberObjEquivHom (U.genericExtensionMorphism Ω) W).symm.injective
    exact ((fiberObjEquivHom (U.genericExtensionMorphism Ω) W).symm_apply_apply w).trans
      (arithmeticConstantFieldLift_fiberPoint k E κ (j ≫ c)
        (U.genericExtensionMorphism Ω)).symm
  have hxE : ηE = xE := by
    have h := finiteEtaleGenericHomFunctionFieldAlgHom_spec W g
    change ηE = g.left at h
    exact h.trans (congrArg (fun a => a.left) hg)
  let Y := constantBaseChangeCompactification k E c
  have : IsIntegral Y := constantBaseChangeCompactification_isIntegral k E c
  let b : Y ⟶ X := ((pullback c).obj (originalConstantFieldCover k E)).hom
  let jY : W.left ⟶ Y := constantBaseChangeOpen k E c j
  let cY : Y ⟶ Spec (.of k) := b ≫ c
  have : IsFiniteEtale b := ((pullback c).obj (originalConstantFieldCover k E)).prop
  have : SmoothOfRelativeDimension 1 cY :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (b ≫ c))
  have : IsProper cY := inferInstanceAs (IsProper (b ≫ c))
  have hker : (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker.comap
        i₀.toMonoidHom =
      (tameProjection (constantBaseChangeCompactificationStructure k E c)
        jY ηE).toMonoidHom.ker := by
    rw [← tameProjection_ker_change_coefficients (X := Y) (U := W.left) cY jY
      (constantBaseChangeCompactificationStructure k E c) ηE]
    apply le_antisymm
    · exact constantCover_wildKer_le k κ r c j E Ω
    · exact constantCover_wildKer_ge k κ r c j E Ω
  have htransport (x : Spec (.of Ω) ⟶ W.left)
      (hx : x ≫ W.hom = U.genericExtensionMorphism Ω) (he : ηE = x) :
      (tameProjection c j (U.genericExtensionMorphism Ω)).toMonoidHom.ker.comap
          (pointedFundamentalGroupHom W.hom x (U.genericExtensionMorphism Ω) hx).toMonoidHom =
        (tameProjection (X := Y) (U := W.left)
          (constantBaseChangeCompactificationStructure k E c) jY x).toMonoidHom.ker := by
    cases he
    exact hker
  exact htransport xE
    (arithmeticConstantFieldLift_comp k E κ (j ≫ c) (U.genericExtensionMorphism Ω)) hxE

end EtaleFundamentalGroups.Tame
