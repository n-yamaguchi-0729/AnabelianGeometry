/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedFirstCenterComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedFirstRealization
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.EtaleMixedHyperbolicType
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.Inertia.PointedSchemeFieldSource
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Full field, closure, first-quotient and closed-center realization -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open EtaleFundamentalGroups.Inertia AlgebraicCurve TopologicalSpace

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsIntegral C₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)

/-- The original mixed map has a semilinear realization on the actual generic
fields and closures. At every closed point of the compactification, including
every boundary point, the map is characterized by decomposition groups in the
marked first quotient. This formulation includes proper curves. -/
@[expose] def EtaleMixedFieldRealization
    (sigma : Set ℕ)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) : Prop :=
  let _ : Algebra k K₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let _ : Algebra k K₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  let E := firstEquivOfMarked sigma π₁ π₂ e he
  ∃ (Φ : K₁ ≃+* K₂) (τ : k ≃+* k)
    (hΦ : ∀ t, Φ (algebraMap k K₁ t) = algebraMap k K₂ (τ t)) (v : C₁ ≅ C₂) (u : U₁ ≅ U₂)
    (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
    (a : Ω₁ ≃+* Ω₂) (ha : ∀ t, a (algebraMap K₁ Ω₁ t) = algebraMap K₂ Ω₂ (Φ t)),
    let F := schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hsource
      k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ
    (v.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
    (u.hom ≫ j₂ = j₁ ≫ v.hom) ∧
    (∀ (x : closedPoints C₁) (y : closedPoints C₂),
      FirstCenterComparison k κ c₁ c₂ j₁ j₂ E.toMulEquiv x y ↔ v.hom x.val = y.val) ∧
    (∀ z : (arithmeticFirstProjection π₁).toMonoidHom.ker, E z.val = F z.val) ∧
    ∃ b : (arithmeticFirstProjection π₂).toMonoidHom.ker,
      ∀ z, F z = b.val⁻¹ * E z * b.val

/-- A path realization furnishes the entire field and center comparison for
the original marked isomorphism, with no condition on the source boundary. -/
theorem etaleMixedFieldRealization_of_first
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ +
      Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (sigma : Set ℕ) (hPrime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ ℓ ≠ ringChar k)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z)
    (hreal : EtaleMixedFirstRealization k κ c₁ c₂ j₁ j₂ η₁ η₂ sigma e he) :
    EtaleMixedFieldRealization k κ c₁ c₂ j₁ j₂ sigma e he := by
  unfold EtaleMixedFieldRealization
  intro alg₁ alg₂ E
  have hTarget := (finiteField_markedMixed_hyperbolic_iff_and_type
    k κ c₁ c₂ j₁ j₂ η₁ η₂ sigma hPrime e he).1.mp hHyper
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  have : IsNoetherian C₂ := LocallyOfFiniteType.isNoetherian c₂
  have : IsNoetherian U₂ := LocallyOfFiniteType.isNoetherian j₂
  have : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  have : IsNormalIntegral C₂ := Smooth.isNormalIntegral_of_isIntegral c₂
  have : Surjective (j₂ ≫ c₂) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  have : GeometricallyIntegral (j₂ ≫ c₂) := GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂
  have : GeometricallyConnected (j₂ ≫ c₂) := GeometricallyIrreducible.geometricallyConnected _
  obtain ⟨τ, v, u, hu, hv, hbase, s, hgeom, b, hb⟩ := hreal
  obtain ⟨Φ, a, ha, hsource, h⟩ := exists_pointedScheme_fieldSourceGroupEquiv u s
  have hΦ := schemeIsoFieldSource_coefficients Φ p₁ p₂ u hsource k (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hbase
  refine ⟨Φ, τ, hΦ, v, u, hsource, a, ha, ?_⟩
  intro F
  have hF (g : π₁ᵉᵗ(η₁)) : F (arithmeticFirstMk (π₁).toMonoidHom.ker g) =
      arithmeticFirstMk (π₂).toMonoidHom.ker
        (continuousConjAut s (fundamentalGroupHom u.hom η₁ g)) :=
    congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) (h g)
  refine ⟨hv, hu, firstCenterComparison_iff_of_pointedScheme k κ c₁ c₂ j₁ j₂
    hTarget E.toMulEquiv u v hu s b.val hb, ?_, b, ?_⟩
  · intro z
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₁).toMonoidHom.ker)
      z.val
    change arithmeticFirstMk (π₁).toMonoidHom.ker g = z.val at hg
    have hk : g ∈ (π₁).toMonoidHom.ker :=
      (arithmeticFirstProjection_apply_mk π₁ g).symm.trans
        ((congrArg (arithmeticFirstProjection π₁) hg).trans z.property)
    rw [← hg]
    exact (hgeom ⟨g, hk⟩).symm.trans (hF g).symm
  · intro z
    obtain ⟨g, rfl⟩ :=
      QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₁).toMonoidHom.ker) z
    exact (hF g).trans (hb g)

end AnabelianGeometry.FiniteField
