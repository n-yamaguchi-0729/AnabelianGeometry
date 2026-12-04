/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedFirstCoverPointExistence
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedProperFirstCoverPointExistence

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

/-! # Rational-point sections on the actual marked tame covers -/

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
  [IsIntegral C₁] [IsIntegral U₁]
  [IsIntegral C₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁]
  (j₁ : U₁ ⟶ C₁) [IsOpenImmersion j₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂]
  (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₂]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (xi₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
  (xi₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))

local notation "b" => Spec.algebraMap k κ
local notation "x₁" => xi₁ ≫ Limits.pullback.snd b (j₁ ≫ c₁)
local notation "x₂" => xi₂ ≫ Limits.pullback.snd b (j₂ ≫ c₂)
local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁
local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)

section CoverPointTransport

variable [CompactSpace U₂]

/-- Point existence on corresponding first covers transports rational sections. -/
private theorem exists_markedTame_rationalPoint_section_of_firstCoverPoints
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma D₁ ≃ₜ* ArithmeticQuotient sigma D₂)
    (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
    (hPointComparison : ∀ (H : OpenSubgroup (ArithmeticFirstQuotient D₁)),
      Function.Surjective ((arithmeticFirstProjection π₁).toMonoidHom.comp H.toSubgroup.subtype) →
      let H₂ := transportFirstOpenSubgroup sigma π₁ π₂ Φ hΦ H
      let N₁ := (firstCoverArithmeticSubgroup D₁ H).comap
        (tameProjection c₁ j₁ x₁).toMonoidHom (tameProjection c₁ j₁ x₁).continuous_toFun
      let N₂ := (firstCoverArithmeticSubgroup D₂ H₂).comap
        (tameProjection c₂ j₂ x₂).toMonoidHom (tameProjection c₂ j₂ x₂).continuous_toFun
      let A₁ := openSubgroupCover (fiber x₁) N₁
      let A₂ := openSubgroupCover (fiber x₂) N₂
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (A₁.hom ≫ (j₁ ≫ c₁))) ↔
        Nonempty (SchemeHomOver (𝟙 (Spec (.of k))) (A₂.hom ≫ (j₂ ≫ c₂)))) :
    ∀ (P : SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁))
      (tP : fiber (ξ k κ ≫ P.val) ≅ fiber x₁),
      ∃ (Q : SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂))
        (tQ : fiber (ξ k κ ≫ Q.val) ≅ fiber x₂),
        ∀ σ : Gal(κ/k),
          TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂)) (tameProjection c₂ j₂ x₂
              (repointedFieldPointGaloisHom k κ Q.val x₂ tQ σ)) =
            originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
              (TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, x₁)) (tameProjection c₁ j₁ x₁
                (repointedFieldPointGaloisHom k κ P.val x₁ tP σ))) := by
  intro P tP
  let T₁ := π₁ᵗ(c₁, j₁, x₁)
  let T₂ := π₁ᵗ(c₂, j₂, x₂)
  let Γ := Gal(κ/k)
  let A₂ := TopologicalAbelianization T₂
  let eA := originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
  let e₁ := firstEquivOfMarked sigma π₁ π₂ Φ hΦ
  let s₁ : Γ →ₜ* T₁ := (tameProjection c₁ j₁ x₁).comp
    (repointedFieldPointGaloisHom k κ P.val x₁ tP)
  have hs₁ (σ : Γ) : π₁ (s₁ σ) = σ :=
    (tameArithmeticProjection_apply_projection k κ c₁ j₁ x₁ _).trans
      (rationalPointSection_arithmetic k κ (j₁ ≫ c₁) P x₁ tP σ)
  let πA : A₂ →ₜ* TopologicalAbelianization Γ := TopologicalAbelianization.map π₂
  let s : ArithmeticSection πA (⊤ : OpenSubgroup (TopologicalAbelianization Γ)) :=
    { hom := ((ContinuousMonoidHom.toContinuousMonoidHom eA).comp
        (TopologicalAbelianization.map s₁)).comp
          (ContinuousMonoidHom.subtype (⊤ : OpenSubgroup (TopologicalAbelianization Γ)).toSubgroup)
      over := fun g => by
        change TopologicalAbelianization.map π₂
          (eA (TopologicalAbelianization.map s₁ g.val)) = g.val
        rw [originalAbelianEquivOfMarked_over_base]
        obtain ⟨σ, hσ⟩ := TopologicalAbelianization.surjective_mk Γ g.val
        rw [← hσ, TopologicalAbelianization.map_apply_mk,
          TopologicalAbelianization.map_apply_mk, hs₁] }
  let ρ₂ : π₁ᵉᵗ(x₂) →ₜ* A₂ :=
    (TopologicalAbelianization.mkₜ T₂).comp (tameProjection c₂ j₂ x₂)
  have hπA (g : π₁ᵉᵗ(x₂)) : πA (ρ₂ g) = TopologicalAbelianization.mk Γ
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂ g) := by
    change TopologicalAbelianization.map π₂
      (TopologicalAbelianization.mk T₂ (tameProjection c₂ j₂ x₂ g)) = _
    rw [TopologicalAbelianization.map_apply_mk, tameArithmeticProjection_apply_projection]
  have hpoints (H : s.Neighborhood) :
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.openCoverDiagram (j₂ ≫ c₂) x₂ ρ₂).obj H).hom) := by
    let a₁ : ArithmeticFirstQuotient D₁ →ₜ* A₂ :=
      (ContinuousMonoidHom.toContinuousMonoidHom eA).comp
        (arithmeticFirstToAbelianization D₁)
    let H₁ := H.val.comap a₁.toMonoidHom a₁.continuous_toFun
    let H₂ := transportFirstOpenSubgroup sigma π₁ π₂ Φ hΦ H₁
    let N₁ := (firstCoverArithmeticSubgroup D₁ H₁).comap
      (tameProjection c₁ j₁ x₁).toMonoidHom (tameProjection c₁ j₁ x₁).continuous_toFun
    let N₂ := (firstCoverArithmeticSubgroup D₂ H₂).comap
      (tameProjection c₂ j₂ x₂).toMonoidHom (tameProjection c₂ j₂ x₂).continuous_toFun
    let W₁ := openSubgroupCover (fiber x₁) N₁
    let W₂ := openSubgroupCover (fiber x₂) N₂
    have hH₁ : Function.Surjective
        ((arithmeticFirstProjection π₁).toMonoidHom.comp H₁.toSubgroup.subtype) := by
      intro σ
      have hmem : arithmeticFirstMk D₁ (s₁ σ) ∈ H₁ := by
        apply H.property
        exact ⟨⟨TopologicalAbelianization.mk Γ σ, trivial⟩, rfl⟩
      refine ⟨⟨arithmeticFirstMk D₁ (s₁ σ), hmem⟩, ?_⟩
      change arithmeticFirstProjection π₁ (arithmeticFirstMk D₁ (s₁ σ)) = σ
      rw [arithmeticFirstProjection_apply_mk]
      exact hs₁ σ
    let ρ₁ : π₁ᵉᵗ(x₁) →ₜ* A₂ := a₁.comp
      ((arithmeticFirstMk D₁).comp (tameProjection c₁ j₁ x₁))
    have hsourceLift : ∃ R : Spec (.of k) ⟶ W₁.left, R ≫ W₁.hom = P.val := by
      apply (rationalPoint_lifts_iff_abelian_section_mem k κ x₁ P.val tP ρ₁ H.val).mpr
      intro σ
      apply H.property
      exact ⟨⟨TopologicalAbelianization.mk Γ σ, trivial⟩, rfl⟩
    have hsource : Nonempty
        (SchemeHomOver (𝟙 (Spec (.of k))) (W₁.hom ≫ (j₁ ≫ c₁))) := by
      obtain ⟨R, hR⟩ := hsourceLift
      refine ⟨⟨R, ?_⟩⟩
      rw [← Category.assoc, hR]
      exact P.property
    have htarget : Nonempty
        (SchemeHomOver (𝟙 (Spec (.of k))) (W₂.hom ≫ (j₂ ≫ c₂))) :=
      (hPointComparison H₁ hH₁).mp hsource
    have hN₂ : N₂ = H.val.comap ρ₂.toMonoidHom ρ₂.continuous_toFun := by
      ext g
      change a₁ (e₁.symm (arithmeticFirstMk D₂ (tameProjection c₂ j₂ x₂ g))) ∈ H.val ↔
        ρ₂ g ∈ H.val
      have hab := originalAbelianEquivOfMarked_toAbelianization sigma π₁ π₂ Φ hΦ
        (e₁.symm (arithmeticFirstMk D₂ (tameProjection c₂ j₂ x₂ g)))
      change a₁ (e₁.symm (arithmeticFirstMk D₂ (tameProjection c₂ j₂ x₂ g))) =
        arithmeticFirstToAbelianization D₂
          (e₁ (e₁.symm (arithmeticFirstMk D₂ (tameProjection c₂ j₂ x₂ g)))) at hab
      rw [e₁.apply_symm_apply, arithmeticFirstToAbelianization_apply_mk] at hab
      change a₁ (e₁.symm (arithmeticFirstMk D₂ (tameProjection c₂ j₂ x₂ g))) = ρ₂ g at hab
      rw [hab]
    change Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
      ((openSubgroupCover (fiber x₂) N₂).hom ≫ (j₂ ≫ c₂))) at htarget
    rw [hN₂] at htarget
    exact htarget
  have : TotallyDisconnectedSpace A₂ :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator T₂) (Subgroup.isClosed_closedCommutator T₂)
  have : QuasiCompact (j₂ ≫ c₂) :=
    (quasiCompact_iff_compactSpace (j₂ ≫ c₂)).mpr inferInstance
  have : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  obtain ⟨Q, tQ, hQ⟩ := exists_rationalPoint_of_abelian_openNeighborhoods
    k κ (j₂ ≫ c₂) x₂ πA s ρ₂ hπA hpoints
  exact ⟨Q, tQ, hQ⟩

end CoverPointTransport

variable [IsNormalIntegral U₁] [IsLocallyNoetherian U₁] [QuasiSeparatedSpace U₁]
  [IsLocallyNoetherian U₂] [QuasiSeparatedSpace U₂] [IsProper c₁] [IsProper c₂]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [Algebra k Ω₁] [Algebra κ Ω₁] [IsScalarTower k κ Ω₁]
  [Algebra k Ω₂] [Algebra κ Ω₂] [IsScalarTower k κ Ω₂]

/-- Rational points are obtained from the actual corresponding tame first
covers and the compatible open-cover tower. No point correspondence or
section geometricity is supplied as an assumption. -/
theorem exists_markedTame_rationalPoint_section [IsAffine U₁] [IsAffine U₂]
    (hX₁ : x₁ = U₁.genericExtensionMorphism Ω₁)
    (hX₂ : x₂ = U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : xi₁ ≫ Limits.pullback.fst b (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
    (hκ₂ : xi₂ ≫ Limits.pullback.fst b (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
    (sigma : Set ℕ)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p)
    (hboundary₁ : ((Set.range j₁)ᶜ).Nonempty)
    (hboundary₂ : ((Set.range j₂)ᶜ).Nonempty) :
    ∀ (Φ : ArithmeticQuotient sigma D₁ ≃ₜ* ArithmeticQuotient sigma D₂)
      (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
      (P : SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁))
      (tP : fiber (ξ k κ ≫ P.val) ≅ fiber x₁),
      ∃ (Q : SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂))
        (tQ : fiber (ξ k κ ≫ Q.val) ≅ fiber x₂),
        ∀ σ : Gal(κ/k),
          TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂)) (tameProjection c₂ j₂ x₂
              (repointedFieldPointGaloisHom k κ Q.val x₂ tQ σ)) =
            originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
              (TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, x₁)) (tameProjection c₁ j₁ x₁
                (repointedFieldPointGaloisHom k κ P.val x₁ tP σ))) := by
  intro Φ hΦ
  refine exists_markedTame_rationalPoint_section_of_firstCoverPoints k κ c₁ j₁ c₂ j₂ xi₁ xi₂
    sigma Φ hΦ (fun H hH => ?_)
  exact nonempty_markedTameFirstCover_points_iff k κ c₁ j₁ c₂ j₂ xi₁ xi₂
    hX₁ hX₂ hκ₁ hκ₂ sigma Φ hΦ H hH ℓ p hℓ hℓp hboundary₁ hboundary₂

/-- The marked isomorphism transports the rational-point sections of proper curves. -/
theorem exists_markedProperTame_rationalPoint_section [IsIso j₁] [IsIso j₂]
    [CompactSpace U₁] [CompactSpace U₂]
    (hX₁ : x₁ = U₁.genericExtensionMorphism Ω₁)
    (hX₂ : x₂ = U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : xi₁ ≫ Limits.pullback.fst b (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
    (hκ₂ : xi₂ ≫ Limits.pullback.fst b (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
    (sigma : Set ℕ)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    ∀ (Φ : ArithmeticQuotient sigma D₁ ≃ₜ* ArithmeticQuotient sigma D₂)
      (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
      (P : SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁))
      (tP : fiber (ξ k κ ≫ P.val) ≅ fiber x₁),
      ∃ (Q : SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂))
        (tQ : fiber (ξ k κ ≫ Q.val) ≅ fiber x₂),
        ∀ σ : Gal(κ/k),
          TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂)) (tameProjection c₂ j₂ x₂
              (repointedFieldPointGaloisHom k κ Q.val x₂ tQ σ)) =
            originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
              (TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, x₁)) (tameProjection c₁ j₁ x₁
                (repointedFieldPointGaloisHom k κ P.val x₁ tP σ))) := by
  intro Φ hΦ
  refine exists_markedTame_rationalPoint_section_of_firstCoverPoints k κ c₁ j₁ c₂ j₂ xi₁ xi₂
    sigma Φ hΦ (fun H hH => ?_)
  exact nonempty_markedProperTameFirstCover_points_iff k κ c₁ j₁ c₂ j₂ xi₁ xi₂
    hX₁ hX₂ hκ₁ hκ₂ sigma Φ hΦ H hH ℓ p hℓ hℓp

/-- Rational-point sections transport under the marked map when both curves
are proper or both have nonempty boundary. -/
theorem exists_markedTame_rationalPoint_section_of_geometry
    [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    (hX₁ : x₁ = U₁.genericExtensionMorphism Ω₁)
    (hX₂ : x₂ = U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : xi₁ ≫ Limits.pullback.fst b (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
    (hκ₂ : xi₂ ≫ Limits.pullback.fst b (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
    (sigma : Set ℕ)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p)
    (hgeometry : (((Set.range j₁)ᶜ).Nonempty ∧ ((Set.range j₂)ᶜ).Nonempty) ∨
      (IsIso j₁ ∧ IsIso j₂)) :
    ∀ (Φ : ArithmeticQuotient sigma D₁ ≃ₜ* ArithmeticQuotient sigma D₂)
      (hΦ : ∀ g, arithmeticProjection sigma π₂ (Φ g) = arithmeticProjection sigma π₁ g)
      (P : SchemeHomOver (𝟙 (Spec (.of k))) (j₁ ≫ c₁))
      (tP : fiber (ξ k κ ≫ P.val) ≅ fiber x₁),
      ∃ (Q : SchemeHomOver (𝟙 (Spec (.of k))) (j₂ ≫ c₂))
        (tQ : fiber (ξ k κ ≫ Q.val) ≅ fiber x₂),
        ∀ σ : Gal(κ/k),
          TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂)) (tameProjection c₂ j₂ x₂
              (repointedFieldPointGaloisHom k κ Q.val x₂ tQ σ)) =
            originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
              (TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, x₁)) (tameProjection c₁ j₁ x₁
                (repointedFieldPointGaloisHom k κ P.val x₁ tP σ))) := by
  rcases hgeometry with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
    have : IsAffine U₁ := isAffine_of_nonempty_curve_boundary k κ c₁ j₁ h₁
    have : IsAffine U₂ := isAffine_of_nonempty_curve_boundary k κ c₂ j₂ h₂
    exact exists_markedTame_rationalPoint_section k κ c₁ j₁ c₂ j₂ xi₁ xi₂
      hX₁ hX₂ hκ₁ hκ₂ sigma ℓ p hℓ hℓp h₁ h₂
  · have : IsIso j₁ := h₁
    have : IsIso j₂ := h₂
    have : CompactSpace U₁ := QuasiCompact.compactSpace_of_compactSpace (j₁ ≫ c₁)
    have : CompactSpace U₂ := QuasiCompact.compactSpace_of_compactSpace (j₂ ≫ c₂)
    exact exists_markedProperTame_rationalPoint_section k κ c₁ j₁ c₂ j₂ xi₁ xi₂
      hX₁ hX₂ hκ₁ hκ₂ sigma ℓ p hℓ hℓp

end FirstCoverPoints

end AnabelianGeometry.FiniteField
