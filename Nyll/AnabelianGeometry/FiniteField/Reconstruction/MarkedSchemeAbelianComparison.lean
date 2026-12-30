/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverSchemeIsomorphism
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorDecompositionAbelianDetection
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality

/-!
# The original full abelian map of the reconstructed scheme

Suppose the original scheme isomorphism realizes the closed-point map
recovered from the given marked mixed isomorphism. The actual scheme
normalization map transports full decomposition subgroups to points with
those same centers. Their original first-cover orbits give actual
conjugators. Interior local reciprocity then detects equality on the
entire arithmetic abelianization, including wild boundary directions.

Only the actual scheme and generic-source squares enter this comparison;
no abelian agreement or decomposition-transport premise is supplied.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]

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

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) x)
  (hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyper₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
  (Φ : U₁.functionField ≃+* U₂.functionField) (τ : k ≃+* k)
  (hΦ :
    let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ c, Φ (algebraMap k U₁.functionField c) = algebraMap k U₂.functionField (τ c))
  (u : U₁ ≅ U₂) (v : X₁ ≅ X₂) (hu : u.hom ≫ j₂ = j₁ ≫ v.hom)
  (hsource : (U₁.fromSpecStalk (genericPoint U₁)) ≫ u.hom =
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ (U₂.fromSpecStalk (genericPoint U₂)))
  (a : (SeparableClosure U₁.functionField) ≃+* (SeparableClosure U₂.functionField))
  (ha : ∀ x, a (algebraMap U₁.functionField (SeparableClosure U₁.functionField) x) =
    algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Φ x))

local notation "eI" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "eS" => schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hsource
  k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
  (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ
local notation "F" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyper₁ hhyper₂
local notation "f" => closedBaseEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyper₁ hhyper₂

omit [IsSepClosed κ] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsAffine U₁] [IsAffine U₂]
  [IsNormalIntegral U₂] [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)] in
include hΦ in
/-- The actual scheme first map uses the original generic Galois map
on both sides, with the same specified closure extension. -/
theorem schemeIsoFirstNormalizationGaloisMap (σ : Gal(Ω₁/F₁)) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    eS (firstNormalizationGaloisMap Ω₁ π₁ σ) =
      firstNormalizationGaloisMap Ω₂ π₂ (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ) := by
  intro baseAlgebra₁ baseAlgebra₂
  change eS (arithmeticFirstMk (π₁).toMonoidHom.ker
    (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁ σ)) =
      arithmeticFirstMk (π₂).toMonoidHom.ker
        (absoluteGenericGaloisToFundamentalGroup U₂ Ω₂
          (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))
  have sourceGalois := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₁ Ω₁) σ
  have targetGalois := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₂ Ω₂)
    (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ)
  have firstRepresentative := schemeIsoFieldSourceFirstEquiv_mk
    Φ a ha p₁ p₂ u hsource k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ
    (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁ σ)
  have schemeGalois := schemeIsoFieldSourceGroupEquiv_galois
    Φ a ha p₁ p₂ u hsource σ
  have sourceFirst := congrArg
    (fun g : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) =>
      eS (arithmeticFirstMk (π₁).toMonoidHom.ker g)) sourceGalois
  have targetFirst :=
    congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) targetGalois
  exact sourceFirst.trans (firstRepresentative.trans
    ((congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) schemeGalois).trans
      targetFirst.symm))

include hpSigma hpq hhyper₁ hhyper₂ hu hΦ in
/-- Realizing the recovered original closed points forces equality of
the entire original arithmetic abelian maps, not merely their ray quotients. -/
theorem markedFirstAbelianEquiv_eq_schemeIso_of_closedBase
    (hbase : ∀ x : closedPoints X₁, v.hom x.val = (f x).val) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁],
      TopologicalAbelianization.congr eI = TopologicalAbelianization.congr eS := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField principalDivisors
  let hs := schemeIsoFirstNormalizationGaloisMap
    k κ c₁ c₂ j₁ j₂ Φ τ hΦ u hsource a ha
  let E := firstCoverSchemeIsoEquiv j₁ j₂ u v hu Φ hsource a ha
    π₁ π₂ (eS).toMulEquiv hs
  apply firstCover_abelianEquiv_eq_of_interior_decomposition k κ c₁ j₁
    (arithmeticFirstProjection π₂) eI eS
    (firstEquivOfMarked_over_base sigma π₁ π₂ e he)
    (schemeIsoFieldSourceFirstEquiv_over_base Φ a ha p₁ p₂ u hsource
      k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ)
  intro x hx _
  let xc : FirstCoverClosedPoint j₁ Ω₁ π₁ := ⟨x, hx⟩
  have hcenters : firstCoverNormalizationBase j₂ Ω₂ π₂ (F xc).val =
      firstCoverNormalizationBase j₂ Ω₂ π₂ (E x) := by
    have hF := congrArg Subtype.val (closedBaseEquivOfMarkedSigma_base
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyper₁ hhyper₂ xc)
    calc
      firstCoverNormalizationBase j₂ Ω₂ π₂ (F xc).val =
          (f (firstCoverClosedPointBase j₁ Ω₁ π₁ xc)).val := hF.symm
      _ = v.hom (firstCoverNormalizationBase j₁ Ω₁ π₁ x) :=
        (hbase (firstCoverClosedPointBase j₁ Ω₁ π₁ xc)).symm
      _ = firstCoverNormalizationBase j₂ Ω₂ π₂ (E x) :=
        (firstCoverSchemeIsoEquiv_base j₁ j₂ u v hu Φ hsource a ha
          π₁ π₂ (eS).toMulEquiv hs x).symm
  obtain ⟨b, hb⟩ := firstCoverNormalizationPoint_exists_smul_of_base_eq
    j₂ Ω₂ π₂ (F xc).val (E x) hcenters
  refine ⟨b, ?_⟩
  have hinput : (MulAction.stabilizer P₁ x).map (eI).toMonoidHom =
      MulAction.stabilizer P₂ (F xc).val :=
    firstCoverClosedPointMapOfMarkedSigma_decomposition
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyper₁ hhyper₂ xc
  have hscheme := firstCoverSchemeIsoEquiv_decomposition
    j₁ j₂ u v hu Φ hsource a ha π₁ π₂ (eS).toMulEquiv hs x
  rw [hinput, ← MulAction.stabilizer_smul_eq_stabilizer_map_conj, hb]
  exact hscheme.symm

end AnabelianGeometry.FiniteField
