/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.DecompositionSectionGeneration
public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSectionFamilies
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.QuasiSectionConstantExtension
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointArithmeticImage
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The reconstructed whole point families generate the original groups

Every original closed first-cover point has an actual open arithmetic
image. Reparametrizing that image by its actual finite fixed field proves
that all literal sections whose ranges fix this point generate its entire
decomposition subgroup. This applies to arbitrary residue degrees and to
both interior and boundary points.

The reconstructed point map preserves and reflects the incidence of every
literal section over every open arithmetic domain. It therefore carries
the entire raw-germ family and the entire set of actual section values to
the corresponding families at the reconstructed point. At a boundary the
family is not replaced by one germ, and a germ shared by several families
is not used to assert that all its representatives fix one point.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

section NativeGeneration

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C U : Scheme} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c]
  (j : U ⟶ C) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))

/-- The actual section family of every original closed first-cover point
generates its whole original decomposition group, including full inertia.
Its open arithmetic image is obtained from the same normalization point. -/
theorem firstCoverNormalizationPoint_closure_openSplittingValues
    (x : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C)) :
    Subgroup.closure (openSplittingValues k κ (arithmeticFirstProjection π)
        (MulAction.stabilizer P x)) = MulAction.stabilizer P x := by
  let D := MulAction.stabilizer P x
  have : TotallyDisconnectedSpace P :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel (π).toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed (π).toMonoidHom.ker)
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (firstCoverNormalizationPoint_decomposition_isCompact j Ω π x)
  have hopen : IsOpen (D.map (arithmeticFirstProjection π).toMonoidHom : Set Gal(κ/k)) := by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    exact firstCoverNormalizationPoint_arithmeticImage_isOpen k κ Ω c j z hx
  exact closure_openSplittingValues_eq k κ (arithmeticFirstProjection π) D hopen

end NativeGeneration

section MarkedFamilies

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))
local notation "X₁" => FirstCoverClosedPoint j₁ Ω₁ π₁

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) x)
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he
local notation "f" => firstCoverClosedPointMapOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

/-- The reconstructed point preserves and reflects each literal section's
incidence, for its original open domain and its original entire range. -/
theorem firstCoverClosedPointMapOfMarkedSigma_section_range_iff
    (x : X₁) {G : OpenSubgroup Gal(κ/k)}
    (s : ArithmeticSection (arithmeticFirstProjection π₁) G) :
    (s.transport e₁ he₁).hom.toMonoidHom.range ≤ MulAction.stabilizer P₂ (f x).val ↔
      s.hom.toMonoidHom.range ≤ MulAction.stabilizer P₁ x.val := by
  have hD := firstCoverClosedPointMapOfMarkedSigma_decomposition
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  constructor
  · intro hs y hy
    obtain ⟨γ, rfl⟩ := hy
    have hmem := hs ⟨γ, rfl⟩
    change e₁ (s.hom γ) ∈ MulAction.stabilizer P₂ (f x).val at hmem
    rw [← hD] at hmem
    obtain ⟨d, hd, heq⟩ := hmem
    exact (e₁).injective heq ▸ hd
  · intro hs y hy
    obtain ⟨γ, rfl⟩ := hy
    rw [← hD]
    exact ⟨s.hom γ, hs ⟨γ, rfl⟩, rfl⟩

/-- Every raw germ belongs to the target point's whole family exactly
when the original germ belongs to the source point's whole family. -/
theorem firstCoverClosedPointMapOfMarkedSigma_quasiSection_mem_iff
    (x : X₁) (r : QuasiSection (arithmeticFirstProjection π₁)) :
    transportQuasiSection e₁ he₁ r ∈
        firstCoverPointQuasiSections j₂ Ω₂ π₂ (f x).val ↔
      r ∈ firstCoverPointQuasiSections j₁ Ω₁ π₁ x.val := by
  have hD := firstCoverClosedPointMapOfMarkedSigma_decomposition
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  have hcomap : (MulAction.stabilizer P₂ (f x).val).comap (e₁).toMonoidHom =
      MulAction.stabilizer P₁ x.val := by
    rw [← hD]
    ext d
    constructor
    · rintro ⟨z, hz, hzd⟩
      exact (e₁).injective hzd ▸ hz
    · intro hd
      exact ⟨d, hd, rfl⟩
  have h := transportQuasiSection_mem_subgroupFamily_iff
    (arithmeticFirstProjection π₁) e₁ he₁ (MulAction.stabilizer P₂ (f x).val) r
  rw [hcomap] at h
  exact h

/-- The same marked raw-germ map sends the entire original closed-point
family onto the entire family at its reconstructed point. -/
theorem image_firstCoverClosedPointMapOfMarkedSigma_quasiSections (x : X₁) :
    transportQuasiSection e₁ he₁ '' firstCoverPointQuasiSections j₁ Ω₁ π₁ x.val =
      firstCoverPointQuasiSections j₂ Ω₂ π₂ (f x).val := by
  let Qe := transportQuasiSectionEquiv e₁ he₁
  ext r
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (firstCoverClosedPointMapOfMarkedSigma_quasiSection_mem_iff
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x s).mpr hs
  · intro hr
    refine ⟨Qe.symm r, ?_, Qe.apply_symm_apply r⟩
    apply (firstCoverClosedPointMapOfMarkedSigma_quasiSection_mem_iff
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
        (Qe.symm r)).mp
    change Qe (Qe.symm r) ∈ _
    rw [Qe.apply_symm_apply]
    exact hr

/-- Literal section values, including every open arithmetic domain, are
transported by the same original first map. -/
theorem image_firstCoverClosedPointMapOfMarkedSigma_openSplittingValues (x : X₁) :
    e₁ '' openSplittingValues k κ (arithmeticFirstProjection π₁)
        (MulAction.stabilizer P₁ x.val) =
      openSplittingValues k κ (arithmeticFirstProjection π₂)
        (MulAction.stabilizer P₂ (f x).val) := by
  rw [image_openSplittingValues_transport k κ (arithmeticFirstProjection π₁)
    (MulAction.stabilizer P₁ x.val) e₁ he₁]
  rw [firstCoverClosedPointMapOfMarkedSigma_decomposition
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x]

/-- The entire identified section family generates precisely the original
target decomposition group under the same induced first map. -/
theorem firstCoverClosedPointMapOfMarkedSigma_generated_section_values (x : X₁) :
    (Subgroup.closure (openSplittingValues k κ (arithmeticFirstProjection π₁)
        (MulAction.stabilizer P₁ x.val))).map (e₁).toMonoidHom =
      MulAction.stabilizer P₂ (f x).val := by
  rw [firstCoverNormalizationPoint_closure_openSplittingValues k κ Ω₁ c₁ j₁ x.val x.property]
  exact firstCoverClosedPointMapOfMarkedSigma_decomposition
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x

end MarkedFamilies

end AnabelianGeometry.FiniteField
