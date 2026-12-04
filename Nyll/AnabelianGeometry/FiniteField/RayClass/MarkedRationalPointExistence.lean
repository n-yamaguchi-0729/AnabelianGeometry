/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointSections
public import Nyll.AnabelianGeometry.FiniteField.RayClass.PositiveGenusRayPointSeparation

public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverH1
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverCompactification
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverGeometry
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.AffineOpenH1PointCount
public import Nyll.AnabelianGeometry.FiniteField.PointSections.InteriorSectionCriterion
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionNeighborhoods
public import Nyll.AnabelianGeometry.FiniteField.RationalPointTower
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FixedPointSections
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupDiagram
public import Nyll.EtaleFundamentalGroups.GaloisCovers.GenericPointBaseChange
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RationalPointFrobenius
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.ArtinFrobeniusDetection
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.AlgebraicCurves.Models.Charts.ProperOpenAffine
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Descent.FlatMorphisms
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaCoverFrobenius
public import Nyll.ProCGroups.Abelian.FirstCoverArithmeticKernel
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ClosedAndCosets
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Galois.Prorepresentability
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Original rational-point sections under a marked tame mixed map -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.FiniteField NeronModelInfra

namespace EtaleFundamentalGroups.Tame

open scoped BigOperators

attribute [local instance] Inertia.smoothOpenCurve

private theorem kernel_map_equiv_of_comm
    {P Q Γ : Type*} [Group P] [Group Q] [Group Γ]
    (p : P →* Γ) (q : Q →* Γ) (e : P ≃* Q)
    (he : ∀ g, q (e g) = p g) : p.ker.map e.toMonoidHom = q.ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).trans hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact (he (e.symm y)).symm.trans
      ((congrArg q (e.apply_symm_apply y)).trans hy)

private theorem tameBasepointChange_arithmetic
    {k : Type u} [Field k] [Finite k] (κ : Type u) [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω') ⟶ U)
    (t : fiber x ≅ fiber y) (g : π₁ᵗ(c, j, x)) :
    tameArithmeticProjection k κ c j y (tameBasepointChange c j t g) =
      tameArithmeticProjection k κ c j x g := by
  obtain ⟨γ, rfl⟩ := tameProjection_surjective c j x g
  rw [tameBasepointChange_projection, tameArithmeticProjection_apply_projection,
    tameArithmeticProjection_apply_projection]
  exact arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ (j ≫ c) x y t γ

/-- A boundary modulus of total residue degree greater than one comes from
a nonempty complement in the actual compactification. -/
theorem boundary_nonempty_of_support_degree
    {k : Type u} [Field k] {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ C) [IsOpenImmersion j] :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (1 : ℤ) < ∑ v ∈ (Inertia.openSourceBoundaryModulus c j).support, (v.deg : ℤ) →
      ((Set.range j)ᶜ).Nonempty := by
  intro coefficient hdegree
  classical
  let m := Inertia.openSourceBoundaryModulus c j
  have hsupport : m.support.Nonempty := by
    by_contra h
    have hzero : m.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change (1 : ℤ) < ∑ v ∈ m.support, (v.deg : ℤ) at hdegree
    rw [hzero, Finset.sum_empty] at hdegree
    exact (by decide : ¬ (1 : ℤ) < 0) hdegree
  obtain ⟨v, hv⟩ := hsupport
  have hvzero : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
  have hvboundary : v ∈ Inertia.openSourceBoundaryPlaces c j := by
    by_contra h
    exact hvzero ((Inertia.openSourceBoundaryModulus_eq_zero_iff c j v).mpr h)
  obtain ⟨x, hx⟩ := (Inertia.openSourcePlaceEquiv c j).surjective v
  refine ⟨x.val, (Inertia.openSourcePlaceEquiv_mem_boundary_iff c j x).mp ?_⟩
  rw [hx]
  exact hvboundary

private theorem rayClassTameAbelianEquiv_rationalPoint
    {k : Type u} [Field k] [Finite k]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ C) [IsOpenImmersion j]
    (P : SchemeHomOver (𝟙 (Spec (.of k))) (j ≫ c)) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) U.functionField] [IsScalarTower k (RatFunc k) U.functionField]
      [FunctionField k U.functionField] [HasPrincipalDivisors k U.functionField],
    let _ : Fintype k := Fintype.ofFinite k
    ∀ (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
      (tP : fiber (ξ k κ ≫ P.val) ≅
        fiber (U.genericExtensionMorphism (SeparableClosure U.functionField))),
      rayClassTameAbelianEquiv c j (rationalPointRayFrobenius c j P) =
        TopologicalAbelianization.mk
          (π₁ᵗ(c, j, U.genericExtensionMorphism (SeparableClosure U.functionField)))
          (tameProjection c j (U.genericExtensionMorphism (SeparableClosure U.functionField))
            (repointedFieldPointGaloisHom k κ P.val
              (U.genericExtensionMorphism (SeparableClosure U.functionField)) tP
              (FiniteField.frobeniusAlgEquivOfAlgebraic k κ))) := by
  intro coefficient rational tower functionField principal finitePoints κ
    fieldκ algebraκ closureκ closedκ tP
  rw [rayClassTameAbelianEquiv_apply]
  exact (tameRationalPointGaloisFrobenius_eq_artin c j P κ tP).symm

section MarkedRationalPoints

variable {k : Type u} [Field k] [Finite k]
  (κ : Type u) [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ U₁ C₂ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral C₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [QuasiSeparatedSpace U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  [GeometricallyConnected c₁]
  (j₁ : U₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (c₂ : C₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  [GeometricallyConnected c₂]
  (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (sigma : Set ℕ)
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism (SeparableClosure F₁)
local notation "η₂" => U₂.genericExtensionMorphism (SeparableClosure F₂)
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂
local notation "π₀₁" => tameArithmeticProjection k κ c₁ j₁ η₁
local notation "π₀₂" => tameArithmeticProjection k κ c₂ j₂ η₂

private theorem markedAbelianEquiv_apply_reverse
    {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [CompactSpace Q]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) (q : Q →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace q.toMonoidHom.ker]
    (Φ : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma q.toMonoidHom.ker)
    (hΦ : ∀ x, arithmeticProjection sigma q (Φ x) = arithmeticProjection sigma π x)
    (hΦinv : ∀ x, arithmeticProjection sigma π (Φ.symm x) =
      arithmeticProjection sigma q x)
    (a : TopologicalAbelianization Q) :
    originalAbelianEquivOfMarked sigma π q Φ hΦ
      (originalAbelianEquivOfMarked sigma q π Φ.symm hΦinv a) = a := by
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk Q a
  rw [originalAbelianEquivOfMarked_apply_mk,
    originalAbelianEquivOfMarked_toAbelianization,
    firstEquivOfMarked_symm sigma π q Φ hΦ hΦinv,
    ContinuousMulEquiv.apply_symm_apply, arithmeticFirstToAbelianization_apply_mk]

omit [GeometricallyConnected c₁] [GeometricallyConnected c₂] in
/-- The marked map gives the unique ray Frobenius correspondence on rational
points when the curves have matching boundary behavior and their point
Frobenius values are injective. -/
theorem existsUnique_markedRayRationalPointEquiv_of_geometry
    [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    (hgeometry : (((Set.range j₁)ᶜ).Nonempty ∧ ((Set.range j₂)ᶜ).Nonempty) ∨
      (IsIso j₁ ∧ IsIso j₂))
    (t₁ : fiber η₁ ≅ fiber x₁) (t₂ : fiber η₂ ≅ fiber x₂)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁]
      [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
      [FunctionField k F₂] [HasPrincipalDivisors k F₂],
    Function.Injective (fun P => rationalPointRayFrobenius c₁ j₁ P) →
    Function.Injective (fun Q => rationalPointRayFrobenius c₂ j₂ Q) →
    ∃! e : SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁) ≃
        SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂),
      ∀ P,
        TopologicalAbelianization.congr (tameBasepointChange c₂ j₂ t₂)
            (rayClassTameAbelianEquiv c₂ j₂ (rationalPointRayFrobenius c₂ j₂ (e P))) =
          originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
            (TopologicalAbelianization.congr (tameBasepointChange c₁ j₁ t₁)
              (rayClassTameAbelianEquiv c₁ j₁ (rationalPointRayFrobenius c₁ j₁ P))) := by
  intro coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ hFrob₁ hFrob₂
  classical
  let : Fintype k := Fintype.ofFinite k
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  have : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  have : GeometricallyIntegral (j₁ ≫ c₁) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (j₁ ≫ c₁)
  have : GeometricallyIntegral (j₂ ≫ c₂) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (j₂ ≫ c₂)
  let : Algebra k (SeparableClosure F₁) :=
    ((algebraMap F₁ (SeparableClosure F₁)).comp (algebraMap k F₁)).toAlgebra
  let : Algebra k (SeparableClosure F₂) :=
    ((algebraMap F₂ (SeparableClosure F₂)).comp (algebraMap k F₂)).toAlgebra
  obtain ⟨a₁, xi₁, hX₁, hκ₁⟩ :=
    exists_genericPoint_geometricBaseChange k κ (SeparableClosure F₁) (j₁ ≫ c₁)
  obtain ⟨a₂, xi₂, hX₂, hκ₂⟩ :=
    exists_genericPoint_geometricBaseChange k κ (SeparableClosure F₂) (j₂ ≫ c₂)
  let : Algebra κ (SeparableClosure F₁) := a₁.toRingHom.toAlgebra
  let : Algebra κ (SeparableClosure F₂) := a₂.toRingHom.toAlgebra
  have : IsScalarTower k κ (SeparableClosure F₁) :=
    IsScalarTower.of_algebraMap_eq' a₁.comp_algebraMap.symm
  have : IsScalarTower k κ (SeparableClosure F₂) :=
    IsScalarTower.of_algebraMap_eq' a₂.comp_algebraMap.symm
  have hraw := exists_markedTame_rationalPoint_section_of_geometry k κ c₁ j₁ c₂ j₂ xi₁ xi₂
    hX₁ hX₂ hκ₁ hκ₂ sigma ℓ p hℓ hℓp hgeometry
  have hreverseGeometry : (((Set.range j₂)ᶜ).Nonempty ∧ ((Set.range j₁)ᶜ).Nonempty) ∨
      (IsIso j₂ ∧ IsIso j₁) :=
    hgeometry.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  have hrawReverse :=
    exists_markedTame_rationalPoint_section_of_geometry k κ c₂ j₂ c₁ j₁ xi₂ xi₁
      hX₂ hX₁ hκ₂ hκ₁ sigma ℓ p hℓ hℓp hreverseGeometry
  rw [hX₁, hX₂] at hraw hrawReverse
  let T₁ := tameBasepointChange c₁ j₁ t₁
  let T₂ := tameBasepointChange c₂ j₂ t₂
  have hT₁ : ∀ g, π₁ (T₁ g) = π₀₁ g := tameBasepointChange_arithmetic κ c₁ j₁ η₁ x₁ t₁
  have hT₂ : ∀ g, π₂ (T₂ g) = π₀₂ g := tameBasepointChange_arithmetic κ c₂ j₂ η₂ x₂ t₂
  have hK₁ : (π₀₁).toMonoidHom.ker.map T₁.toMulEquiv.toMonoidHom = (π₁).toMonoidHom.ker :=
    kernel_map_equiv_of_comm (π₀₁).toMonoidHom (π₁).toMonoidHom T₁.toMulEquiv hT₁
  have hK₂ : (π₀₂).toMonoidHom.ker.map T₂.toMulEquiv.toMonoidHom = (π₂).toMonoidHom.ker :=
    kernel_map_equiv_of_comm (π₀₂).toMonoidHom (π₂).toMonoidHom T₂.toMulEquiv hT₂
  let B₁ := arithmeticCongr sigma (π₀₁).toMonoidHom.ker (π₁).toMonoidHom.ker T₁ hK₁
  let B₂ := arithmeticCongr sigma (π₀₂).toMonoidHom.ker (π₂).toMonoidHom.ker T₂ hK₂
  have hB₁ := arithmeticCongr_over_base sigma π₀₁ π₁ T₁ hK₁ hT₁
  have hB₂ := arithmeticCongr_over_base sigma π₀₂ π₂ T₂ hK₂ hT₂
  let Φ₀ := B₁.trans (Φ.trans B₂.symm)
  have hΦ₀ : ∀ g, arithmeticProjection sigma π₀₂ (Φ₀ g) =
      arithmeticProjection sigma π₀₁ g := by
    intro g
    change arithmeticProjection sigma π₀₂ (B₂.symm (Φ (B₁ g))) = _
    have h := hB₂ (B₂.symm (Φ (B₁ g)))
    rw [B₂.apply_symm_apply] at h
    exact h.symm.trans ((hΦ (B₁ g)).trans (hB₁ g))
  let E₀ := originalAbelianEquivOfMarked sigma π₀₁ π₀₂ Φ₀ hΦ₀
  let E := originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
  let AB₁ := TopologicalAbelianization.congr T₁
  let AB₂ := TopologicalAbelianization.congr T₂
  have hnatural (a : TopologicalAbelianization (π₁ᵗ(c₁, j₁, η₁))) :
      AB₂ (E₀ a) = E (AB₁ a) :=
    originalAbelianEquivOfMarked_naturality sigma π₀₁ π₀₂ Φ₀ hΦ₀ π₁ π₂ Φ hΦ
      T₁ T₂ hK₁ hK₂ (fun g => B₂.apply_symm_apply (Φ (B₁ g))) a
  let R₁ := SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁)
  let R₂ := SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂)
  let f₁ : R₁ → TopologicalAbelianization (π₁ᵗ(c₁, j₁, x₁)) := fun P =>
    AB₁ (rayClassTameAbelianEquiv c₁ j₁ (rationalPointRayFrobenius c₁ j₁ P))
  let f₂ : R₂ → TopologicalAbelianization (π₁ᵗ(c₂, j₂, x₂)) := fun Q =>
    AB₂ (rayClassTameAbelianEquiv c₂ j₂ (rationalPointRayFrobenius c₂ j₂ Q))
  have hf₁ : Function.Injective f₁ := AB₁.injective.comp
    ((rayClassTameAbelianEquiv c₁ j₁).injective.comp
      hFrob₁)
  have hf₂ : Function.Injective f₂ := AB₂.injective.comp
    ((rayClassTameAbelianEquiv c₂ j₂).injective.comp
      hFrob₂)
  have hforward (P : R₁) : ∃ Q : R₂, f₂ Q = E (f₁ P) := by
    obtain ⟨tP⟩ := nonempty_fiber_iso (ξ k κ ≫ P.val) η₁
    obtain ⟨Q, tQ, hQ⟩ := hraw Φ₀ hΦ₀ P tP
    have hcanonical : rayClassTameAbelianEquiv c₂ j₂ (rationalPointRayFrobenius c₂ j₂ Q) =
        E₀ (rayClassTameAbelianEquiv c₁ j₁ (rationalPointRayFrobenius c₁ j₁ P)) := by
      rw [rayClassTameAbelianEquiv_rationalPoint c₂ j₂ Q κ tQ,
        rayClassTameAbelianEquiv_rationalPoint c₁ j₁ P κ tP]
      exact hQ (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    exact ⟨Q, (congrArg AB₂ hcanonical).trans (hnatural _)⟩
  have hΦ₀inv : ∀ g, arithmeticProjection sigma π₀₁ (Φ₀.symm g) =
      arithmeticProjection sigma π₀₂ g := by
    intro g
    have h := hΦ₀ (Φ₀.symm g)
    rw [Φ₀.apply_symm_apply] at h
    exact h.symm
  let E₀inv := originalAbelianEquivOfMarked sigma π₀₂ π₀₁ Φ₀.symm hΦ₀inv
  have hE₀inv (a : TopologicalAbelianization (π₁ᵗ(c₂, j₂, η₂))) : E₀ (E₀inv a) = a :=
    markedAbelianEquiv_apply_reverse sigma π₀₁ π₀₂ Φ₀ hΦ₀ hΦ₀inv a
  have hreverse (Q : R₂) : ∃ P : R₁, f₂ Q = E (f₁ P) := by
    obtain ⟨tQ⟩ := nonempty_fiber_iso (ξ k κ ≫ Q.val) η₂
    obtain ⟨P, tP, hP⟩ := hrawReverse Φ₀.symm hΦ₀inv Q tQ
    have hcanonical : rayClassTameAbelianEquiv c₁ j₁ (rationalPointRayFrobenius c₁ j₁ P) =
        E₀inv (rayClassTameAbelianEquiv c₂ j₂ (rationalPointRayFrobenius c₂ j₂ Q)) := by
      rw [rayClassTameAbelianEquiv_rationalPoint c₁ j₁ P κ tP,
        rayClassTameAbelianEquiv_rationalPoint c₂ j₂ Q κ tQ]
      exact hP (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    have hcanonical' : E₀
        (rayClassTameAbelianEquiv c₁ j₁ (rationalPointRayFrobenius c₁ j₁ P)) =
          rayClassTameAbelianEquiv c₂ j₂ (rationalPointRayFrobenius c₂ j₂ Q) :=
      (congrArg E₀ hcanonical).trans (hE₀inv _)
    exact ⟨P, (congrArg AB₂ hcanonical'.symm).trans (hnatural _)⟩
  let f : R₁ → R₂ := fun P => (hforward P).choose
  have hf (P : R₁) : f₂ (f P) = E (f₁ P) := (hforward P).choose_spec
  have hinjective : Function.Injective f := by
    intro P Q h
    apply hf₁
    apply E.injective
    exact (hf P).symm.trans ((congrArg f₂ h).trans (hf Q))
  have hsurjective : Function.Surjective f := by
    intro Q
    obtain ⟨P, hP⟩ := hreverse Q
    exact ⟨P, hf₂ ((hf P).trans hP.symm)⟩
  let e : R₁ ≃ R₂ := Equiv.ofBijective f ⟨hinjective, hsurjective⟩
  refine ⟨e, hf, ?_⟩
  intro e' he'
  apply Equiv.ext
  intro P
  apply hf₂
  exact (he' P).trans (hf P).symm

/-- The original marked tame mixed isomorphism gives the unique bijection
of actual rational points preserving the literal original ray Frobenius
values in full tame abelianization. The supplied fiber comparisons are
retained by the naturality square of that same marked map. -/
theorem existsUnique_markedRayRationalPointEquiv_of_fiberIso
    (t₁ : fiber η₁ ≅ fiber x₁) (t₂ : fiber η₂ ≅ fiber x₂)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁]
      [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
      [FunctionField k F₂] [HasPrincipalDivisors k F₂],
    (1 : ℤ) < ∑ v ∈ (Inertia.openSourceBoundaryModulus c₁ j₁).support, (v.deg : ℤ) →
    (1 : ℤ) < ∑ v ∈ (Inertia.openSourceBoundaryModulus c₂ j₂).support, (v.deg : ℤ) →
    ∃! e : SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁) ≃
        SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂),
      ∀ P,
        TopologicalAbelianization.congr (tameBasepointChange c₂ j₂ t₂)
            (rayClassTameAbelianEquiv c₂ j₂ (rationalPointRayFrobenius c₂ j₂ (e P))) =
          originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
            (TopologicalAbelianization.congr (tameBasepointChange c₁ j₁ t₁)
              (rayClassTameAbelianEquiv c₁ j₁ (rationalPointRayFrobenius c₁ j₁ P))) := by
  intro coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ hdegree₁ hdegree₂
  have : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  have : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  have : GeometricallyIntegral c₁ := Smooth.geometricallyIntegral_of_geometricallyConnected c₁
  have : GeometricallyIntegral c₂ := Smooth.geometricallyIntegral_of_geometricallyConnected c₂
  exact existsUnique_markedRayRationalPointEquiv_of_geometry κ c₁ j₁ c₂ j₂ sigma x₁ x₂
    (Or.inl ⟨boundary_nonempty_of_support_degree c₁ j₁ hdegree₁,
      boundary_nonempty_of_support_degree c₂ j₂ hdegree₂⟩)
    t₁ t₂ Φ hΦ ℓ p hℓ hℓp
    (rationalPointRayFrobenius_injective c₁ j₁ hdegree₁)
    (rationalPointRayFrobenius_injective c₂ j₂ hdegree₂)

omit [GeometricallyConnected c₁] [GeometricallyConnected c₂] in
/-- The marked isomorphism between proper positive-genus curves determines
the unique bijection of rational points that preserves ray Frobenius values
under the supplied fiber comparisons. -/
theorem existsUnique_markedProperRayRationalPointEquiv_of_fiberIso
    [IsIso j₁] [IsIso j₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    (hg₁ : 0 < SmoothProperCurve.geometricGenus k c₁)
    (hg₂ : 0 < SmoothProperCurve.geometricGenus k c₂)
    (t₁ : fiber η₁ ≅ fiber x₁) (t₂ : fiber η₂ ≅ fiber x₂)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
      [FunctionField k F₁] [HasPrincipalDivisors k F₁]
      [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
      [FunctionField k F₂] [HasPrincipalDivisors k F₂],
    ∃! e : SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁) ≃
        SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂),
      ∀ P,
        TopologicalAbelianization.congr (tameBasepointChange c₂ j₂ t₂)
            (rayClassTameAbelianEquiv c₂ j₂ (rationalPointRayFrobenius c₂ j₂ (e P))) =
          originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
            (TopologicalAbelianization.congr (tameBasepointChange c₁ j₁ t₁)
              (rayClassTameAbelianEquiv c₁ j₁ (rationalPointRayFrobenius c₁ j₁ P))) := by
  intro coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂
  exact existsUnique_markedRayRationalPointEquiv_of_geometry κ c₁ j₁ c₂ j₂ sigma x₁ x₂
    (Or.inr ⟨inferInstance, inferInstance⟩) t₁ t₂ Φ hΦ ℓ p hℓ hℓp
    (rationalPointRayFrobenius_injective_of_genus_pos c₁ j₁ hg₁)
    (rationalPointRayFrobenius_injective_of_genus_pos c₂ j₂ hg₂)

end MarkedRationalPoints

end EtaleFundamentalGroups.Tame
