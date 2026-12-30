/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.GeometricOrbitClosedCenter
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.PointedFirstDecomposition
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Closed points of a proper or punctured curve from the marked first action -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open EtaleFundamentalGroups.Inertia TopologicalSpace

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [CompactSpace U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₁ ≫ c₁)]
  [GeometricallyConnected (j₂ ≫ c₂)]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "η₁" => U₁.genericExtensionMorphism Ω₁
local notation "η₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) η₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) η₂
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

/-- The decomposition criterion compares two closed centers using only the
marked first map. Lifts may be chosen in the full first-cover normalizations. -/
@[expose] def FirstCenterComparison
    (E : P₁ ≃* P₂) (x : closedPoints X₁) (y : closedPoints X₂) : Prop :=
  ∃ (z : FirstCoverNormalizationPoint j₁ Ω₁ π₁)
    (t : FirstCoverNormalizationPoint j₂ Ω₂ π₂),
    firstCoverNormalizationBase j₁ Ω₁ π₁ z = x.val ∧
    firstCoverNormalizationBase j₂ Ω₂ π₂ t = y.val ∧
    (MulAction.stabilizer P₁ z).map E.toMonoidHom = MulAction.stabilizer P₂ t

omit [IsNormalIntegral X₁] [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected (j₁ ≫ c₁)] in
/-- For every realization of the full first map, this intrinsic comparison is
the graph of the induced map of closed points of the compactifications. -/
theorem firstCenterComparison_iff_of_pointedScheme
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c₂ +
      Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (E : P₁ ≃* P₂)
    (u : U₁ ≅ U₂) (v : X₁ ≅ X₂) (hu : u.hom ≫ j₂ = j₁ ≫ v.hom)
    (s : fiber (η₁ ≫ u.hom) ≅ fiber η₂)
    (b : P₂)
    (hb : ∀ g : π₁ᵉᵗ(η₁), arithmeticFirstMk (π₂).toMonoidHom.ker
        (continuousConjAut s (fundamentalGroupHom u.hom η₁ g)) =
      b⁻¹ * E (arithmeticFirstMk (π₁).toMonoidHom.ker g) * b)
    (x : closedPoints X₁) (y : closedPoints X₂) :
    FirstCenterComparison k κ c₁ c₂ j₁ j₂ E x y ↔ v.hom x.val = y.val := by
  let f := E.trans (MulAut.conj b⁻¹)
  have hf (g : π₁ᵉᵗ(η₁)) : f (arithmeticFirstMk (π₁).toMonoidHom.ker g) =
      arithmeticFirstMk (π₂).toMonoidHom.ker
        (continuousConjAut s (fundamentalGroupHom u.hom η₁ g)) := by
    change b⁻¹ * E (arithmeticFirstMk (π₁).toMonoidHom.ker g) * (b⁻¹)⁻¹ = _
    rw [inv_inv]
    exact (hb g).symm
  have hcancel : (MulAut.conj b).toMonoidHom.comp f.toMonoidHom = E.toMonoidHom := by
    apply MonoidHom.ext
    intro z
    change b * (b⁻¹ * E z * (b⁻¹)⁻¹) * b⁻¹ = E z
    rw [inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      mul_assoc, mul_inv_cancel, mul_one]
  have hpoint (z : FirstCoverNormalizationPoint j₁ Ω₁ π₁) :
      ∃ t : FirstCoverNormalizationPoint j₂ Ω₂ π₂,
        firstCoverNormalizationBase j₂ Ω₂ π₂ t =
          v.hom (firstCoverNormalizationBase j₁ Ω₁ π₁ z) ∧
        (MulAction.stabilizer P₁ z).map E.toMonoidHom = MulAction.stabilizer P₂ t := by
    obtain ⟨t, ht, hD⟩ := exists_pointedScheme_firstDecomposition
      u j₁ j₂ v hu π₁ π₂ s f hf z
    refine ⟨b • t, (firstCoverNormalizationBase_smul j₂ Ω₂ π₂ b t).trans ht, ?_⟩
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, ← hD, Subgroup.map_map, hcancel]
  constructor
  · rintro ⟨z, t, hz, ht, hD⟩
    obtain ⟨t', ht', hD'⟩ := hpoint z
    rw [hz] at ht'
    have htclosed : IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ t} : Set X₂) := by
      rw [ht]
      exact y.property
    have ht'closed : IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ t'} : Set X₂) := by
      rw [ht', ← Set.image_singleton]
      exact v.hom.homeomorph.isClosedMap _ x.property
    exact ht'.symm.trans ((firstCoverNormalizationBase_eq_of_stabilizers
      k κ c₂ j₂ hHyper t' t ht'closed htclosed (hD'.symm.trans hD)).trans ht)
  · intro h
    obtain ⟨z, hz⟩ := firstCoverNormalizationBase_surjective j₁ Ω₁ π₁ x.val
    obtain ⟨t, ht, hD⟩ := hpoint z
    exact ⟨z, t, hz, ht.trans ((congrArg v.hom hz).trans h), hD⟩

end AnabelianGeometry.FiniteField
