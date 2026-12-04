/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.OpenInteriorSectionReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSectionFamilies
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The original interior raw quasi-sections under the same marked map

The interior subset consists of raw germs having an actual interior section
representative. It is exactly the union of the original interior first-cover
point families. The open-neighborhood point calculation proves that this
subset is preserved by the given marked mixed isomorphism on every original
arithmetic domain. The induced map remains the original raw-germ map; no
cohomological or conjugacy quotient replaces it.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section InteriorSet

variable {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)

/-- Actual raw germs having an interior representative, with every original
open arithmetic domain allowed. -/
def interiorQuasiSections : Set (QuasiSection (arithmeticFirstProjection π)) :=
  {q | ∃ (G : OpenSubgroup Γ) (s : ArithmeticSection (arithmeticFirstProjection π) G),
    s.quasiSection = q ∧ s.IsInteriorGeometric j Ω (arithmeticFirstMk π.toMonoidHom.ker)}

/-- The interior subset is the union of the actual point-family sets over
the original closed interior points. -/
theorem mem_interiorQuasiSections_iff_firstCoverPoint
    (q : QuasiSection (arithmeticFirstProjection π)) :
    q ∈ interiorQuasiSections j Ω π ↔
      ∃ x : FirstCoverNormalizationPoint j Ω π,
        IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ∧
          firstCoverNormalizationBase j Ω π x ∈ Set.range j ∧
            q ∈ firstCoverPointQuasiSections j Ω π x := by
  constructor
  · rintro ⟨G, s, hsq, hs⟩
    obtain ⟨x, hclosed, hopen, hstab⟩ :=
      (s.isInteriorGeometric_iff_exists_firstCoverNormalizationPoint j Ω π).mp hs
    exact ⟨x, hclosed, hopen, G, s, hsq, hstab⟩
  · rintro ⟨x, hclosed, hopen, G, s, hsq, hstab⟩
    exact ⟨G, s, hsq,
      (s.isInteriorGeometric_iff_exists_firstCoverNormalizationPoint j Ω π).mpr
        ⟨x, hclosed, hopen, hstab⟩⟩

end InteriorSet

variable (k κ : Type uGeom) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
  [Algebra k κ] [IsSepClosure k κ]
  {F₁ : Type uField₁} {F₂ : Type uField₂} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
  (M₁ : CurveModel k F₁) (M₂ : CurveModel k F₂)
  {U₁ U₂ : Scheme.{uGeom}}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsAffine U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  [IsAffine U₂] [QuasiSeparatedSpace U₂]
  (j₁ : U₁ ⟶ M₁.C) (j₂ : U₂ ⟶ M₂.C)
  [IsOpenImmersion j₁] [QuasiCompact j₁] [QuasiSeparated j₁]
  [IsOpenImmersion j₂] [QuasiCompact j₂] [QuasiSeparated j₂]
  {Ω₁ Ω₂ : Type uGeom} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
    (j₁ ≫ M₁.toBase))]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
    (j₂ ≫ M₂.toBase))]

local notation "π₁" => arithmeticFundamentalGroupHom k κ
  (j₁ ≫ M₁.toBase) (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ
  (j₂ ≫ M₂.toBase) (U₂.genericExtensionMorphism Ω₂)

variable
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ M₁.toBase)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ M₂.toBase)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ M₂.toBase)
        (U₂.genericExtensionMorphism Ω₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ M₁.toBase)
        (U₁.genericExtensionMorphism Ω₁)) x)

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he

include hpSigma hpq in
/-- The actual raw-germ map preserves and reflects the interior subset.
This follows from the proved open-cover calculation for the same marking. -/
theorem transportQuasiSection_mem_interiorQuasiSections_iff_of_markedSigma
    (r : QuasiSection (arithmeticFirstProjection π₁)) :
    transportQuasiSection e₁ he₁ r ∈ interiorQuasiSections j₂ Ω₂ π₂ ↔
      r ∈ interiorQuasiSections j₁ Ω₁ π₁ := by
  constructor
  · rintro ⟨G, t, ht, htInterior⟩
    let s := (transportEquiv e₁ he₁ (G := G)).symm t
    have hs : s.transport e₁ he₁ = t := (transportEquiv e₁ he₁).apply_symm_apply t
    have hsq : s.quasiSection = r := by
      apply (transportQuasiSectionEquiv e₁ he₁).injective
      exact (congrArg quasiSection hs).trans ht
    have hInterior := isInteriorGeometric_transport_iff_of_markedSigma_openSubgroup
      k κ M₁ M₂ j₁ j₂ sigma p hpSigma q hpq e he G s
    rw [hs] at hInterior
    exact ⟨G, s, hsq, hInterior.mpr htInterior⟩
  · rintro ⟨G, s, hs, hsInterior⟩
    refine ⟨G, s.transport e₁ he₁, congrArg (transportQuasiSection e₁ he₁) hs, ?_⟩
    exact (isInteriorGeometric_transport_iff_of_markedSigma_openSubgroup
      k κ M₁ M₂ j₁ j₂ sigma p hpSigma q hpq e he G s).mp hsInterior

include hpSigma hpq in
/-- Equality of the entire original interior raw-germ subsets under the
first-quotient map induced by the given marked mixed isomorphism. -/
theorem image_transportQuasiSection_interiorQuasiSections_of_markedSigma :
    transportQuasiSection e₁ he₁ '' interiorQuasiSections j₁ Ω₁ π₁ =
      interiorQuasiSections j₂ Ω₂ π₂ := by
  let E := transportQuasiSectionEquiv e₁ he₁
  ext r
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (transportQuasiSection_mem_interiorQuasiSections_iff_of_markedSigma
      k κ M₁ M₂ j₁ j₂ sigma p hpSigma q hpq e he s).mpr hs
  · intro hr
    refine ⟨E.symm r, ?_, E.apply_symm_apply r⟩
    apply (transportQuasiSection_mem_interiorQuasiSections_iff_of_markedSigma
      k κ M₁ M₂ j₁ j₂ sigma p hpSigma q hpq e he (E.symm r)).mp
    change E (E.symm r) ∈ _
    rw [E.apply_symm_apply]
    exact hr

end AnabelianGeometry.FiniteField.ArithmeticSection
