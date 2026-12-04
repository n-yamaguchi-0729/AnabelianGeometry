/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointNeighborhoods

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

/-! # Rational points on the actual marked tame first covers -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.FiniteField EtaleCohomology.Classical NeronModelInfra

namespace AnabelianGeometry.FiniteField

section FirstCoverPoints

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ U₁ C₂ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁] [IsAffine U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral C₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [IsAffine U₂] [QuasiSeparatedSpace U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  (j₁ : U₁ ⟶ C₁) [IsOpenImmersion j₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [Algebra k Ω₁] [Algebra κ Ω₁] [IsScalarTower k κ Ω₁]
  [Algebra k Ω₂] [Algebra κ Ω₂] [IsScalarTower k κ Ω₂]
  (xi₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
  (xi₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))

local notation "b" => Spec.algebraMap k κ
local notation "x₁" => xi₁ ≫ Limits.pullback.snd b (j₁ ≫ c₁)
local notation "x₂" => xi₂ ≫ Limits.pullback.snd b (j₂ ≫ c₂)
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)

omit [IsSepClosed κ] in
/-- The actual H¹ comparison of the supplied marked tame mixed map gives
rational points on the actual corresponding open covers. Their proper
models and geometric connectedness are constructed from the same subgroup. -/
theorem nonempty_markedTameFirstCover_points_iff
    (hX₁ : x₁ = U₁.genericExtensionMorphism Ω₁)
    (hX₂ : x₂ = U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : xi₁ ≫ Limits.pullback.fst b (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
    (hκ₂ : xi₂ ≫ Limits.pullback.fst b (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma D₁ ≃ₜ* ArithmeticQuotient sigma D₂)
    (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
    (H : OpenSubgroup (ArithmeticFirstQuotient D₁))
    (hH : Function.Surjective
      ((arithmeticFirstProjection π₁).toMonoidHom.comp H.toSubgroup.subtype))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p)
    (hboundary₁ : ((Set.range j₁)ᶜ).Nonempty)
    (hboundary₂ : ((Set.range j₂)ᶜ).Nonempty) :
    let H₂ := transportFirstOpenSubgroup sigma π₁ π₂ Φ hΦ H
    let N₁ := (firstCoverArithmeticSubgroup D₁ H).comap
      (tameProjection c₁ j₁ x₁).toMonoidHom (tameProjection c₁ j₁ x₁).continuous_toFun
    let N₂ := (firstCoverArithmeticSubgroup D₂ H₂).comap
      (tameProjection c₂ j₂ x₂).toMonoidHom (tameProjection c₂ j₂ x₂).continuous_toFun
    let A₁ := openSubgroupCover (fiber x₁) N₁
    let A₂ := openSubgroupCover (fiber x₂) N₂
    let : A₁.left.Over (Spec (.of k)) := ⟨A₁.hom ≫ (j₁ ≫ c₁)⟩
    let : A₂.left.Over (Spec (.of k)) := ⟨A₂.hom ≫ (j₂ ≫ c₂)⟩
    Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (A₁.left ↘ Spec (.of k))) ↔
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (A₂.left ↘ Spec (.of k))) := by
  intro H₂ N₁ N₂ A₁ A₂ over₁ over₂
  let Ψ := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
  have hH₂ : Function.Surjective
      ((arithmeticFirstProjection π₂).toMonoidHom.comp H₂.toSubgroup.subtype) := by
    intro γ
    obtain ⟨q, hq⟩ := hH γ
    have hmem : Ψ q.val ∈ H₂ := by
      change Ψ.symm (Ψ q.val) ∈ H
      rw [ContinuousMulEquiv.symm_apply_apply]
      exact q.property
    exact ⟨⟨Ψ q.val, hmem⟩,
      (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ q.val).trans hq⟩
  obtain ⟨Cbar₁, d₁, i₁, _, proper₁, smooth₁, geometric₁, open₁, square₁, -⟩ :=
    exists_tameFirstCover_compactification_geometry k κ c₁ j₁ xi₁ H hH hboundary₁
  obtain ⟨Cbar₂, d₂, i₂, _, proper₂, smooth₂, geometric₂, open₂, square₂, -⟩ :=
    exists_tameFirstCover_compactification_geometry k κ c₂ j₂ xi₂ H₂ hH₂ hboundary₂
  have : IsOpenImmersion i₁ := open₁
  have : IsOpenImmersion i₂ := open₂
  have hstruct₁ : i₁ ≫ (d₁ ≫ c₁) = A₁.hom ≫ (j₁ ≫ c₁) := by
    rw [← Category.assoc, square₁, Category.assoc]
  have hstruct₂ : i₂ ≫ (d₂ ≫ c₂) = A₂.hom ≫ (j₂ ≫ c₂) := by
    rw [← Category.assoc, square₂, Category.assoc]
  have : IsFiniteEtale A₁.hom := A₁.prop
  have : IsFiniteEtale A₂.hom := A₂.prop
  have : IsAffine ((Functor.fromPUnit U₁).obj A₁.right) := inferInstanceAs (IsAffine U₁)
  have : IsAffine ((Functor.fromPUnit U₂).obj A₂.right) := inferInstanceAs (IsAffine U₂)
  have : IsAffine A₁.left := isAffine_of_isAffineHom A₁.hom
  have : IsAffine A₂.left := isAffine_of_isAffineHom A₂.hom
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  let _properOver₁ : Cbar₁.Over (Spec (.of k)) := ⟨d₁ ≫ c₁⟩
  let _properOver₂ : Cbar₂.Over (Spec (.of k)) := ⟨d₂ ≫ c₂⟩
  have : IsProper (Cbar₁ ↘ Spec (.of k)) := proper₁
  have : IsProper (Cbar₂ ↘ Spec (.of k)) := proper₂
  have : SmoothOfRelativeDimension 1 (Cbar₁ ↘ Spec (.of k)) := smooth₁
  have : SmoothOfRelativeDimension 1 (Cbar₂ ↘ Spec (.of k)) := smooth₂
  have : GeometricallyIntegral (Cbar₁ ↘ Spec (.of k)) := geometric₁
  have : GeometricallyIntegral (Cbar₂ ↘ Spec (.of k)) := geometric₂
  have : ConnectedSpace ↑(Limits.pullback b (A₁.left ↘ Spec (.of k))) :=
    connectedSpace_tameFirstCover k κ c₁ j₁ xi₁ H hH
  have : ConnectedSpace ↑(Limits.pullback b (A₂.left ↘ Spec (.of k))) :=
    connectedSpace_tameFirstCover k κ c₂ j₂ xi₂ H₂ hH₂
  have hunit : IsUnit (ℓ : k) := isUnit_iff_ne_zero.mpr
    (CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : ℓ.Prime) hℓp.symm)
  let : Fintype k := Fintype.ofFinite k
  have coverComparison := exists_original_tameFirstCover_h1_frobenius_comparison
    k κ c₁ j₁ c₂ j₂ xi₁ xi₂ hX₁ hX₂ hκ₁ hκ₂ sigma Φ hΦ H hH ℓ hℓ hunit
  have actualComparison :
      ∃ E : rationalEllAdicCohomology ℓ (Limits.pullback (A₂.hom ≫ (j₂ ≫ c₂)) b) 1 ≃ₗ[ℚ_[ℓ]]
          rationalEllAdicCohomology ℓ (Limits.pullback (A₁.hom ≫ (j₁ ≫ c₁)) b) 1,
        ∀ a, E (rationalEllAdicFrobenius ℓ k κ A₂.left 1 a) =
          rationalEllAdicFrobenius ℓ k κ A₁.left 1 (E a) := by
    with_reducible exact coverComparison
  obtain ⟨E, hE⟩ := actualComparison
  let ell : ℕ+ := ⟨ℓ, (Fact.out : ℓ.Prime).pos⟩
  have : Fact (ell : ℕ).Prime := ‹Fact ℓ.Prime›
  let pointCount := affineOpen_nonempty_rationalPoints_iff_of_equivariant k κ
    (UX := A₁.left) (UY := A₂.left) (CX := Cbar₁) (CY := Cbar₂)
    i₁ i₂ hstruct₁ hstruct₂ ell p hℓp
  have equivariantPointCount := pointCount E
  have points := equivariantPointCount hE
  with_reducible exact points

end FirstCoverPoints

end AnabelianGeometry.FiniteField
