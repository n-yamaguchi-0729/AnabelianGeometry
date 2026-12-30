/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSeparatedness
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverSchemeIsomorphism
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.AnabelianGeometry.WeightFiltration.ModelIsoPlaceComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedSchemeAbelianComparison
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceCurveModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Mathlib.Algebra.Group.Hom.Defs
public import Batteries.Logic

/-!
# Closed-center rigidity of actual scheme isomorphisms

The native first-Galois squares of two actual open-curve isomorphisms
transport the original decomposition subgroups. If their first maps differ
by inner conjugation, separatedness identifies the corresponding first-cover
points up to that same conjugation. Inner action fixes the original center,
so both compactification isomorphisms agree at every closed center.

The normalization comparison includes nonrational closed points and boundary
points. Over a fixed finite field, rigidity of normalized orders upgrades
closed-center equality to equality of the actual scheme isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

variable
  (u₁ u₂ : U₁ ≅ U₂) (v₁ v₂ : X₁ ≅ X₂)
  (hu₁ : u₁.hom ≫ j₂ = j₁ ≫ v₁.hom) (hu₂ : u₂.hom ≫ j₂ = j₁ ≫ v₂.hom)
  (Φ Ψ : U₁.functionField ≃+* U₂.functionField)
  (hsource₁ : U₁.fromSpecStalk (genericPoint U₁) ≫ u₁.hom =
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ U₂.fromSpecStalk (genericPoint U₂))
  (hsource₂ : U₁.fromSpecStalk (genericPoint U₁) ≫ u₂.hom =
    Spec.map (CommRingCat.ofHom Ψ.symm.toRingHom) ≫ U₂.fromSpecStalk (genericPoint U₂))
  (a b : SeparableClosure U₁.functionField ≃+* SeparableClosure U₂.functionField)
  (ha : ∀ x, a (algebraMap U₁.functionField (SeparableClosure U₁.functionField) x) =
    algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Φ x))
  (hb : ∀ x, b (algebraMap U₁.functionField (SeparableClosure U₁.functionField) x) =
    algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Ψ x))
  (e₁ e₂ :
    ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))))) ≃*
    ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))))))
  (he₁ : ∀ σ : Gal(SeparableClosure U₁.functionField/U₁.functionField),
    e₁ (firstNormalizationGaloisMap (SeparableClosure U₁.functionField)
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) σ) =
    firstNormalizationGaloisMap (SeparableClosure U₂.functionField)
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField)))
      (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))
  (he₂ : ∀ σ : Gal(SeparableClosure U₁.functionField/U₁.functionField),
    e₂ (firstNormalizationGaloisMap (SeparableClosure U₁.functionField)
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) σ) =
    firstNormalizationGaloisMap (SeparableClosure U₂.functionField)
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField)))
      (FunctionField.nativeFieldIsoGaloisEquiv Ψ b hb σ))
  (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

include hu₁ hu₂ hsource₁ hsource₂ ha hb he₁ he₂ hhyperbolic in
/-- Inner-related native first maps give the same actual closed-center map.
The first-Galois squares are those of the specified scheme and closure maps;
their decomposition transport is proved by normalization functoriality. -/
theorem schemeIso_closedCenters_eq_of_first_inner
    (δ : P₂) (hinner : ∀ g, e₂ g = δ * e₁ g * δ⁻¹)
    (z : X₁) (hz : IsClosed ({z} : Set X₁)) : v₁.hom z = v₂.hom z := by
  let E₁ := firstCoverSchemeIsoEquiv j₁ j₂ u₁ v₁ hu₁ Φ hsource₁ a ha π₁ π₂ e₁ he₁
  let E₂ := firstCoverSchemeIsoEquiv j₁ j₂ u₂ v₂ hu₂ Ψ hsource₂ b hb π₁ π₂ e₂ he₂
  obtain ⟨x, hx⟩ := firstCoverNormalizationBase_surjective j₁ Ω₁ π₁ z
  have hcenter₁ : firstCoverNormalizationBase j₂ Ω₂ π₂ (E₁ x) = v₁.hom z := by
    rw [firstCoverSchemeIsoEquiv_base, hx]
  have hcenter₂ : firstCoverNormalizationBase j₂ Ω₂ π₂ (E₂ x) = v₂.hom z := by
    rw [firstCoverSchemeIsoEquiv_base, hx]
  have hclosed₁ : IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ (E₁ x)} : Set X₂) := by
    rw [hcenter₁]
    simpa only [Set.image_singleton] using v₁.hom.isClosedMap {z} hz
  have hclosed₂ : IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ (E₂ x)} : Set X₂) := by
    rw [hcenter₂]
    simpa only [Set.image_singleton] using v₂.hom.isClosedMap {z} hz
  have hclosedδ : IsClosed
      ({firstCoverNormalizationBase j₂ Ω₂ π₂ (δ • E₁ x)} : Set X₂) := by
    rw [firstCoverNormalizationBase_smul]
    exact hclosed₁
  have hD : MulAction.stabilizer P₂ (E₂ x) = MulAction.stabilizer P₂ (δ • E₁ x) := by
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      ← firstCoverSchemeIsoEquiv_decomposition j₁ j₂ u₁ v₁ hu₁ Φ hsource₁ a ha π₁ π₂ e₁ he₁,
      ← firstCoverSchemeIsoEquiv_decomposition j₁ j₂ u₂ v₂ hu₂ Ψ hsource₂ b hb π₁ π₂ e₂ he₂,
      Subgroup.map_map]
    apply congrArg (fun f : P₁ →* P₂ => (MulAction.stabilizer P₁ x).map f)
    apply MonoidHom.ext
    exact hinner
  have hpoint : E₂ x = δ • E₁ x :=
    firstCoverNormalizationPoint_eq_of_stabilizer_eq k κ Ω₂ c₂ j₂ hhyperbolic
      (E₂ x) (δ • E₁ x) hclosed₂ hclosedδ hD
  have hcenters := congrArg (firstCoverNormalizationBase j₂ Ω₂ π₂) hpoint
  rw [firstCoverNormalizationBase_smul, hcenter₁, hcenter₂] at hcenters
  exact hcenters.symm

section FixedBase

open AlgebraicCurve

/-- The original generic-point source of an integral scheme is dominant. -/
theorem fixedSourceDominant (U : Scheme) [IsIntegral U] :
    IsDominant (U.fromSpecStalk (genericPoint U)) :=
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]

include hu₁ hu₂ hsource₁ hsource₂ ha hb he₁ he₂ hhyperbolic in
/-- Inner-related native first maps determine the actual open and proper
scheme isomorphisms. No compatibility of their coefficient automorphisms is
needed: closed-center rigidity also fixes the residue-field maps. -/
theorem schemeIso_eq_of_first_inner_without_scalar_assumptions
    (δ : P₂) (hinner : ∀ g, e₂ g = δ * e₁ g * δ⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  have : IsDominant j₁ :=
    ⟨j₁.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j₁⟩
  have : IsDominant j₂ :=
    ⟨j₂.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j₂⟩
  have hp₁ : (p₁ ≫ j₁) ≫ c₁ = Spec.map (CommRingCat.ofHom (algebraMap k F₁)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁)
  have hp₂ : (p₂ ≫ j₂) ≫ c₂ = Spec.map (CommRingCat.ofHom (algebraMap k F₂)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)
  let M₁ := CurveModel.ofGenericFieldSource c₁ (p₁ ≫ j₁) hp₁
  let M₂ := CurveModel.ofGenericFieldSource c₂ (p₂ ≫ j₂) hp₂
  have hv : v₁ = v₂ :=
    WeightFiltration.modelIso_eq_of_closedCenters M₁ M₂ v₁ v₂
      (fun x => schemeIso_closedCenters_eq_of_first_inner k κ c₁ c₂ j₁ j₂
        u₁ u₂ v₁ v₂ hu₁ hu₂ Φ Ψ hsource₁ hsource₂ a b ha hb e₁ e₂ he₁ he₂
        hhyperbolic δ hinner x.val x.property)
  refine ⟨?_, hv⟩
  apply Iso.ext
  apply (cancel_mono j₂).mp
  rw [hu₁, hu₂, hv]

include hu₁ hu₂ hsource₁ hsource₂ ha hb he₁ he₂ hhyperbolic in
/-- Inner-related native first maps determine actual open-curve and proper
isomorphisms with the same scalar automorphism. No scalar linearity of either
isomorphism is required. -/
theorem schemeIso_eq_of_first_inner_of_common_semilinearity
    (τ : k ≃+* k)
    (hv₁ : v₁.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁)
    (hv₂ : v₂.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁)
    (δ : P₂) (hinner : ∀ g, e₂ g = δ * e₁ g * δ⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  have : IsDominant j₁ :=
    ⟨j₁.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j₁⟩
  have : IsDominant j₂ :=
    ⟨j₂.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j₂⟩
  have hp₁ : (p₁ ≫ j₁) ≫ c₁ = Spec.map (CommRingCat.ofHom (algebraMap k F₁)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁)
  have hp₂ : (p₂ ≫ j₂) ≫ c₂ = Spec.map (CommRingCat.ofHom (algebraMap k F₂)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)
  let M₁ := CurveModel.ofGenericFieldSource c₁ (p₁ ≫ j₁) hp₁
  let M₂ := CurveModel.ofGenericFieldSource c₂ (p₂ ≫ j₂) hp₂
  have hv : v₁ = v₂ :=
    WeightFiltration.modelIso_eq_of_closedPoints_of_common_semilinearity
      M₁ M₂ v₁ v₂ τ hv₁ hv₂
      (fun x => schemeIso_closedCenters_eq_of_first_inner k κ c₁ c₂ j₁ j₂
        u₁ u₂ v₁ v₂ hu₁ hu₂ Φ Ψ hsource₁ hsource₂ a b ha hb e₁ e₂ he₁ he₂
        hhyperbolic δ hinner x.val x.property)
  refine ⟨?_, hv⟩
  apply Iso.ext
  apply (cancel_mono j₂).mp
  rw [hu₁, hu₂, hv]

include hu₁ hu₂ hsource₁ hsource₂ ha hb he₁ he₂ hhyperbolic in
/-- Over a fixed finite field, inner-related native first maps determine
both actual scheme isomorphisms, including their residue-field maps. -/
theorem schemeIso_eq_of_first_inner
    (hv₁ : v₁.hom ≫ c₂ = c₁) (hv₂ : v₂.hom ≫ c₂ = c₁)
    (δ : P₂) (hinner : ∀ g, e₂ g = δ * e₁ g * δ⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  have hid : Spec.map (CommRingCat.ofHom (RingEquiv.refl k).toRingHom) =
      𝟙 (Spec (.of k)) := Spec.map_id _
  exact schemeIso_eq_of_first_inner_of_common_semilinearity k κ c₁ c₂ j₁ j₂
    u₁ u₂ v₁ v₂ hu₁ hu₂ Φ Ψ hsource₁ hsource₂ a b ha hb e₁ e₂ he₁ he₂ hhyperbolic
    (RingEquiv.refl k) (by rw [hid, Category.comp_id]; exact hv₁)
    (by rw [hid, Category.comp_id]; exact hv₂) δ hinner

omit [Finite k] [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsNormalIntegral U₁] [IsAffine U₂] [IsNormalIntegral U₂]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] in
private theorem genericSourceFieldEquiv_fixes_base
    (u : U₁ ≅ U₂) (Φ : F₁ ≃+* F₂)
    (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
    (hu : u.hom ≫ (j₂ ≫ c₂) = j₁ ≫ c₁) (r : k) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    Φ (algebraMap k F₁ r) = algebraMap k F₂ r := by
  intro baseAlgebra₁ baseAlgebra₂
  have hs : Spec.map (CommRingCat.ofHom (algebraMap k F₂) ≫
      CommRingCat.ofHom Φ.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap k F₁)) := by
    rw [Spec.map_comp, ← fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂),
      ← Category.assoc, ← hsource, Category.assoc, hu,
      fromSpecStalk_genericPoint_comp_base]
  have h := congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of F₁ => f r)
    (Spec.map_injective hs)
  exact (congrArg Φ h).symm.trans (Φ.apply_symm_apply _)

include hu₁ hu₂ hsource₁ hsource₂ ha hb hhyperbolic in
/-- Geometric inner equivalence of the actual full fundamental-group maps
of two fixed-base open-curve isomorphisms forces equality of the isomorphisms,
including their proper extensions. The first-Galois comparison is derived
from the specified scheme and closure maps. -/
theorem schemeIso_eq_of_full_geometric_inner
    (hv₁ : v₁.hom ≫ c₂ = c₁) (hv₂ : v₂.hom ≫ c₂ = c₁)
    (δ : (π₂).toMonoidHom.ker)
    (hinner : ∀ g : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁),
      let deltaValue : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) := δ.val
      let firstValue : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) :=
        schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u₁ hsource₁ g
      let secondValue : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) :=
        schemeIsoFieldSourceGroupEquiv Ψ b hb p₁ p₂ u₂ hsource₂ g
      secondValue = deltaValue * firstValue * deltaValue⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      u₁ = u₂ ∧ v₁ = v₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  have : IsNormalIntegral X₁ := IsNormalIntegral.of_isOpenImmersion v₁.hom
  let : Fintype k := Fintype.ofFinite k
  have hΦ := genericSourceFieldEquiv_fixes_base k c₁ c₂ j₁ j₂ u₁ Φ hsource₁
    (by rw [← Category.assoc, hu₁, Category.assoc, hv₁])
  have hΨ := genericSourceFieldEquiv_fixes_base k c₁ c₂ j₁ j₂ u₂ Ψ hsource₂
    (by rw [← Category.assoc, hu₂, Category.assoc, hv₂])
  let E₁ := schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u₁ hsource₁
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) (RingEquiv.refl k) hΦ
  let E₂ := schemeIsoFieldSourceFirstEquiv Ψ b hb p₁ p₂ u₂ hsource₂
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) (RingEquiv.refl k) hΨ
  have hE₁ := schemeIsoFirstNormalizationGaloisMap
    k κ c₁ c₂ j₁ j₂ Φ (RingEquiv.refl k) hΦ u₁ hsource₁ a ha
  have hE₂ := schemeIsoFirstNormalizationGaloisMap
    k κ c₁ c₂ j₁ j₂ Ψ (RingEquiv.refl k) hΨ u₂ hsource₂ b hb
  apply schemeIso_eq_of_first_inner k κ c₁ c₂ j₁ j₂
    u₁ u₂ v₁ v₂ hu₁ hu₂ Φ Ψ hsource₁ hsource₂ a b ha hb
    E₁.toMulEquiv E₂.toMulEquiv hE₁ hE₂ hhyperbolic hv₁ hv₂
    (arithmeticFirstMk (π₂).toMonoidHom.ker δ.val)
  intro g
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₁).toMonoidHom.ker) g
  change arithmeticFirstMk (π₂).toMonoidHom.ker
      (schemeIsoFieldSourceGroupEquiv Ψ b hb p₁ p₂ u₂ hsource₂ z) = _
  let targetProjection := arithmeticFirstMk (π₂).toMonoidHom.ker
  have firstRepresentative := schemeIsoFieldSourceFirstEquiv_mk
    Φ a ha p₁ p₂ u₁ hsource₁ k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) (RingEquiv.refl k) hΦ z
  have projectedInner := congrArg targetProjection (hinner z)
  let firstValue : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) :=
    schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u₁ hsource₁ z
  have outerProduct := map_mul targetProjection (δ.val * firstValue) δ.val⁻¹
  have productFactors := congrArg₂ (fun x y : P₂ => x * y)
    (map_mul targetProjection δ.val firstValue)
    (map_inv targetProjection δ.val)
  have representativeTransport := congrArg
    (fun t : P₂ => targetProjection δ.val * t * (targetProjection δ.val)⁻¹)
    firstRepresentative.symm
  exact projectedInner.trans
    (outerProduct.trans (productFactors.trans representativeTransport))

end FixedBase

end AnabelianGeometry.FiniteField
