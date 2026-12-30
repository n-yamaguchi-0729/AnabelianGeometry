/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedSchemeAbelianComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericMarkedRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericSourceSchemeCoordinates
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers

/-!
# Full arithmetic abelian comparison for the actual supplied generic fields

The canonical native comparison is applied after the proved original
source-coordinate change. Its recovered closed-point map is the same map
by equivariance uniqueness. The actual scheme-induced first square then
brings the entire arithmetic abelian equality back to the supplied native
fields. The rational presentation needed for the canonical local-global
detection is supplied by the original smooth generic source.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

private local instance smoothOpenCurve
    {k : Type} [Field k] {X U : Scheme}
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j] : SmoothOfRelativeDimension 1 (j ≫ c) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))

variable (k κ : Type) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
  (p₁ : Spec (.of F₁) ⟶ U₁) [IsDominant p₁] [IsPreimmersion p₁]
  (hp₁ : p₁ ≫ (j₁ ≫ c₁) = Spec.map (CommRingCat.ofHom (algebraMap k F₁)))
  (p₂ : Spec (.of F₂) ⟶ U₂) [IsDominant p₂] [IsPreimmersion p₂]
  (hp₂ : p₂ ≫ (j₂ ≫ c₂) = Spec.map (CommRingCat.ofHom (algebraMap k F₂)))

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure K₁
local notation "Ω₂" => SeparableClosure K₂
local notation "N₁" => SeparableClosure F₁
local notation "N₂" => SeparableClosure F₂
local notation "pC₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "pC₂" => U₂.fromSpecStalk (genericPoint U₂)

local notation "πs₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (ξ F₁ N₁ ≫ p₁)
local notation "πs₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (ξ F₂ N₂ ≫ p₂)
local notation "πc₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism Ω₁)
local notation "πc₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism Ω₂)
local notation "D₁" => sourceCanonicalNativeFirstEquiv p₁ k κ (j₁ ≫ c₁)
local notation "D₂" => sourceCanonicalNativeFirstEquiv p₂ k κ (j₂ ≫ c₂)

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
  (e : ArithmeticQuotient sigma
      ((arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (ξ F₁(SeparableClosure F₁) ≫ p₁))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      ((arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (ξ F₂(SeparableClosure F₂) ≫ p₂))).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (ξ F₂(SeparableClosure F₂) ≫ p₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (ξ F₁(SeparableClosure F₁) ≫ p₁)) x)
  (hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyper₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
  (Φ : F₁ ≃+* F₂) (τ : k ≃+* k)
  (hΦ : ∀ x, Φ (algebraMap k F₁ x) = algebraMap k F₂ (τ x))
  (u : U₁ ≅ U₂) (v : X₁ ≅ X₂) (hu : u.hom ≫ j₂ = j₁ ≫ v.hom)
  (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
  (a : (SeparableClosure F₁) ≃+* (SeparableClosure F₂))
  (ha : ∀ x, a (algebraMap F₁ (SeparableClosure F₁) x) = algebraMap F₂ (SeparableClosure F₂) (Φ x))

local notation "eC" => genericNativeCanonicalMarkedEquiv k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e
local notation "heC" => genericNativeCanonicalMarkedEquiv_over_base
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he
local notation "eI" => firstEquivOfMarked sigma πs₁ πs₂ e he
local notation "eS" => schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hsource
  k κ (j₁ ≫ c₁) (j₂ ≫ c₂) hp₁ hp₂ τ hΦ
local notation "ΦC" => genericSourceCanonicalFieldEquiv p₁ p₂ Φ
local notation "aC" => genericSourceCanonicalClosureEquiv p₁ p₂ a
local notation "haC" => genericSourceCanonicalClosureEquiv_algebraMap p₁ p₂ Φ a ha
local notation "hΦC" => genericSourceCanonicalFieldEquiv_base
  p₁ p₂ Φ k (j₁ ≫ c₁) (j₂ ≫ c₂) hp₁ hp₂ τ hΦ
local notation "hsourceC" => genericSourceCanonicalSchemeSquare p₁ p₂ Φ u hsource

include hpSigma hpq hhyper₁ hhyper₂ hu hΦ in
/-- Realizing the recovered closed-point map identifies the entire
original arithmetic abelian map in the actual supplied generic fields. -/
theorem genericMarkedFirstAbelianEquiv_eq_schemeIso_of_closedBase
    (hbase : ∀ x : closedPoints X₁,
      v.hom x.val = (genericMarkedClosedBaseEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ p₂
        sigma p hpSigma q hpq e he hhyper₁ hhyper₂ x).val) :
    TopologicalAbelianization.congr eI = TopologicalAbelianization.congr eS := by
  let _ : Algebra k K₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let _ : Algebra k K₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  let presentation := CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) pC₁
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  let _ : Algebra (RatFunc k) K₁ := presentation.val
  let _ : IsScalarTower k (RatFunc k) K₁ := presentation.property.1
  let _ : FunctionField k K₁ := presentation.property.2.1
  let _ : HasPrincipalDivisors k K₁ :=
    CurveModel.genericFieldSource_hasPrincipalDivisors (j₁ ≫ c₁) pC₁
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  have hX := genericNativeCanonicalMarkedEquiv_closedBase
    k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he p hpSigma q hpq hhyper₁ hhyper₂
  have hbaseC (x : closedPoints X₁) :
      v.hom x.val = (closedBaseEquivOfMarkedSigma k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq eC heC hhyper₁ hhyper₂ x).val :=
    (hbase x).trans (congrArg (fun E : closedPoints X₁ ≃ closedPoints X₂ => (E x).val) hX)
  have hcanonical := markedFirstAbelianEquiv_eq_schemeIso_of_closedBase
    k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq eC heC hhyper₁ hhyper₂
    ΦC τ hΦC u v hu hsourceC aC haC hbaseC
  apply ContinuousMulEquiv.ext
  intro x
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk
    (ArithmeticFirstQuotient (πs₁).toMonoidHom.ker) x
  apply (TopologicalAbelianization.congr D₂).injective
  change TopologicalAbelianization.mk _ (D₂ (eI g)) =
    TopologicalAbelianization.mk _ (D₂ (eS g))
  rw [genericNativeCanonicalMarkedEquiv_first,
    genericSourceCanonicalFirstSquare]
  exact congrArg (fun h => h (TopologicalAbelianization.mk _ (D₁ g))) hcanonical

include hp₁ hp₂ hpSigma hpq hhyper₁ hhyper₂ hu hΦ in
/-- The same comparison on the full supplied-source fundamental groups.
The original first-quotient map is an isomorphism on full abelianizations,
so no boundary quotient is introduced in passing back to the full groups. -/
theorem genericMarkedArithmeticAbelianEquiv_eq_schemeIso_of_closedBase
    (hbase : ∀ x : closedPoints X₁,
      v.hom x.val = (genericMarkedClosedBaseEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ p₂
        sigma p hpSigma q hpq e he hhyper₁ hhyper₂ x).val) :
    arithmeticAbelianEquivOfMarked sigma πs₁ πs₂ e he =
      TopologicalAbelianization.congr
        (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource) := by
  have hfirst := genericMarkedFirstAbelianEquiv_eq_schemeIso_of_closedBase
    k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq e he hhyper₁ hhyper₂
    Φ τ hΦ u v hu hsource a ha hbase
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(ξ F₁ N₁ ≫ p₁) z
  apply (arithmeticFirstAbelianizationEquiv (πs₂).toMonoidHom.ker).symm.injective
  change (arithmeticFirstAbelianizationEquiv (πs₂).toMonoidHom.ker).symm
      (arithmeticAbelianEquivOfFirst (πs₁).toMonoidHom.ker (πs₂).toMonoidHom.ker eI
        (TopologicalAbelianization.mk _ g)) = _
  let schemeMap : π₁ᵉᵗ(ξ F₁ N₁ ≫ p₁) ≃ₜ* π₁ᵉᵗ(ξ F₂ N₂ ≫ p₂) :=
    schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource
  have comparison := arithmeticAbelianEquivOfFirst_comparison
    (πs₁).toMonoidHom.ker (πs₂).toMonoidHom.ker eI
    (TopologicalAbelianization.mk _ g)
  have sourceProjection :=
    arithmeticFirstAbelianizationEquiv_symm_apply_mk (πs₁).toMonoidHom.ker g
  have firstIdentification := congrArg
    (fun comparisonMap :
      TopologicalAbelianization (ArithmeticFirstQuotient (πs₁).toMonoidHom.ker) ≃ₜ*
        TopologicalAbelianization (ArithmeticFirstQuotient (πs₂).toMonoidHom.ker) =>
      comparisonMap (TopologicalAbelianization.mk _
        (arithmeticFirstMk (πs₁).toMonoidHom.ker g))) hfirst
  have firstRepresentative := TopologicalAbelianization.congr_apply_mk
    eS (arithmeticFirstMk (πs₁).toMonoidHom.ker g)
  have schemeFirstCoordinate := schemeIsoFieldSourceFirstEquiv_mk
    Φ a ha p₁ p₂ u hsource k κ (j₁ ≫ c₁) (j₂ ≫ c₂) hp₁ hp₂ τ hΦ g
  have schemeRepresentative := TopologicalAbelianization.congr_apply_mk schemeMap g
  have targetProjection :=
    arithmeticFirstAbelianizationEquiv_symm_apply_mk (πs₂).toMonoidHom.ker (schemeMap g)
  have leftProjection := (comparison.trans
    (congrArg (TopologicalAbelianization.congr eI) sourceProjection)).trans
      firstIdentification
  have leftRepresentative := (leftProjection.trans firstRepresentative).trans
    (congrArg (TopologicalAbelianization.mk
      (ArithmeticFirstQuotient (πs₂).toMonoidHom.ker)) schemeFirstCoordinate)
  have rightRepresentative := (congrArg
    (arithmeticFirstAbelianizationEquiv (πs₂).toMonoidHom.ker).symm schemeRepresentative).trans
      targetProjection
  exact leftRepresentative.trans rightRepresentative.symm

include hp₁ hp₂ hpSigma hpq hhyper₁ hhyper₂ hu hΦ in
/-- The full abelian comparison for the same marking in supplied structural coordinates. -/
theorem genericMarkedArithmeticAbelianEquiv_eq_schemeIso_of_closedBase_of_structure_eq
    (r₁ : U₁ ⟶ Spec (.of k)) (r₂ : U₂ ⟶ Spec (.of k))
    (hr₁ : j₁ ≫ c₁ = r₁) (hr₂ : j₂ ≫ c₂ = r₂)
    (er : ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom k κ r₁
          (ξ F₁(SeparableClosure F₁) ≫ p₁)).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom k κ r₂
          (ξ F₂(SeparableClosure F₂) ≫ p₂)).toMonoidHom.ker)
    (her : ∀ x, arithmeticProjection sigma
        (arithmeticFundamentalGroupHom k κ r₂ (ξ F₂(SeparableClosure F₂) ≫ p₂)) (er x) =
      arithmeticProjection sigma
        (arithmeticFundamentalGroupHom k κ r₁ (ξ F₁(SeparableClosure F₁) ≫ p₁)) x)
    (hbase : ∀ x : closedPoints X₁,
      v.hom x.val = (genericMarkedClosedBaseEquivOfSigma_of_structure_eq
        k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq
        r₁ r₂ hr₁ hr₂ er her hhyper₁ hhyper₂ x).val) :
    arithmeticAbelianEquivOfMarked sigma
        (arithmeticFundamentalGroupHom k κ r₁ (ξ F₁(SeparableClosure F₁) ≫ p₁))
        (arithmeticFundamentalGroupHom k κ r₂ (ξ F₂(SeparableClosure F₂) ≫ p₂)) er her =
      TopologicalAbelianization.congr
        (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource) := by
  subst r₁
  subst r₂
  exact genericMarkedArithmeticAbelianEquiv_eq_schemeIso_of_closedBase
    k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq er her hhyper₁ hhyper₂
    Φ τ hΦ u v hu hsource a ha hbase

end AnabelianGeometry.FiniteField
