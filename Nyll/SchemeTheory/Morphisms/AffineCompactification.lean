/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Set
public import Mathlib.Util.WithWeakNamespace
public import StacksFrontier.AlgebraicGeometry.Divisors.Norm.NonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.RingTheory.IntegralClosure.Normalization
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.Transcendence
public import Nyll.SchemeTheory.ProjectiveSpace.AwayRatio
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.Morphisms.ProperBirationalSeparated
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension

import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.RestrictOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.StalkDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.UniversallyCatenaryExamples

/-!
# Graph compactification and finite normalization

The graph construction preserves the given map on the entire specified open.
The normalization is finite over a locally algebraic scheme and restricts to an
isomorphism on normal opens. Universal catenarity gives equality of local dimensions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AbelianVarieties.NOSProofs.VarietyNormalization.AlgebraicGeometry.NormalizationOfVariety

/-- The structure map of an affine chart is locally of finite type. -/
theorem chart_finiteType {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    {U : Y.Opens} (hU : IsAffineOpen U) :
    let _ : Algebra k Γ(Y, U) := q.sectionsAlgebra U
    Algebra.FiniteType k Γ(Y, U) := by
  have eq : Spec.map (q.sectionsRingMap U) = hU.fromSpec ≫ q := by
    rw [Scheme.Hom.sectionsRingMap, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec q (isAffineOpen_top _) hU _
  have ft : LocallyOfFiniteType (Spec.map (q.sectionsRingMap U)) := by
    rw [eq]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft

end AbelianVarieties.NOSProofs.VarietyNormalization.AlgebraicGeometry.NormalizationOfVariety

namespace AlgebraicGeometry

/-- Extend a map to a proper target by taking its graph closure over the source. -/
theorem exists_isProper_isOpenImmersion_range_eq_preimage_comp_eq_of_isProper
    {P Y S : Scheme.{u}} (p : P ⟶ S) (q : Y ⟶ S) [IsProper q] [IsIntegral P]
    (U : P.Opens) [QuasiCompact U.ι] (hU : (U : Set P).Nonempty)
    (g : (U : Scheme.{u}) ⟶ Y) (hg : g ≫ q = U.ι ≫ p) :
    ∃ (P' : Scheme.{u}) (β : P' ⟶ P) (s : (U : Scheme.{u}) ⟶ P') (g' : P' ⟶ Y),
      IsIntegral P' ∧ IsProper β ∧ IsOpenImmersion s ∧ s ≫ β = U.ι ∧
      Set.range s.base = β.base ⁻¹' (U : Set P) ∧ s ≫ g' = g ∧ g' ≫ q = β ≫ p := by
  have hi := OpenGraphClosure.isIso_restrictLift p q U g hg
  have hopen : IsOpenImmersion (OpenGraphClosure.inclusion p q U g hg) := by
    rw [← OpenGraphClosure.restrictLift_fst]
    infer_instance
  refine ⟨OpenGraphClosure.closure p q U g hg, OpenGraphClosure.projection p q U g hg,
    OpenGraphClosure.inclusion p q U g hg, OpenGraphClosure.secondProjection p q U g hg,
    OpenGraphClosure.isIntegral_closure p q U g hg (U.isOpen.dense hU),
    inferInstance, hopen, OpenGraphClosure.inclusion_comp_projection p q U g hg,
    OpenGraphClosure.range_inclusion p q U g hg,
    OpenGraphClosure.inclusion_comp_secondProjection p q U g hg, ?_⟩
  simp only [OpenGraphClosure.secondProjection, OpenGraphClosure.projection,
    Category.assoc, pullback.condition]

/-- A finite normalization of a locally algebraic integral scheme preserves stalk
dimension and is an isomorphism on every open with integrally closed stalks. -/
theorem exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral
    (k : Type u) [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [LocallyOfFiniteType q] :
    ∃ (Y' : Scheme.{u}) (ν : Y' ⟶ Y), IsIntegral Y' ∧
      (∀ z : Y', IsIntegrallyClosed (Y'.presheaf.stalk z)) ∧ IsFinite ν ∧
      Function.Surjective ν.base ∧
      (∀ z : Y', ringKrullDim (Y'.presheaf.stalk z) =
        ringKrullDim (Y.presheaf.stalk (ν.base z))) ∧
      ∀ U : Y.Opens, (∀ z ∈ U, IsIntegrallyClosed (Y.presheaf.stalk z)) → IsIso (ν ∣_ U) := by
  let hY := finite_irreducibleComponents_of_locallyOfFiniteType k q
  let ν := Y.normalization hY
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have hfin : IsFinite ν := isFinite_normalizationOverField k q
  have hdom : IsDominant ν := isDominant_normalizationOverField k q
  have hsurj : Surjective ν := Y.surjective_normalization hY
  refine ⟨Y.normalizationScheme hY, ν, inferInstance,
    (Y.isNormal_normalizationScheme hY).stalk_normal, hfin, ν.surjective,
    ringKrullDim_stalk_eq_of_locallyQuasiFinite ν
      (Scheme.isUniversallyCatenary_of_locallyOfFiniteType_over_field k q), ?_⟩
  intro U hU
  cases isEmpty_or_nonempty U.toScheme with
  | inl h => infer_instance
  | inr h =>
    let x := Classical.choice h
    obtain ⟨z, hz⟩ := ν.surjective x.val
    have : Nonempty (ν ⁻¹ᵁ U).toScheme :=
      ⟨⟨z, show ν z ∈ U from hz.symm ▸ x.property⟩⟩
    have : IsNormal U.toScheme := by
      refine ⟨fun _ ↦ inferInstance, fun y ↦ ?_⟩
      have : IsIntegrallyClosed (Y.presheaf.stalk (U.ι y)) := hU y.val y.property
      exact IsIntegrallyClosed.of_equiv (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv
    have : IsFinite (ν ∣_ U) := MorphismProperty.of_isPullback (P := @IsFinite)
      (isPullback_morphismRestrict ν U).flip hfin
    exact isIso_of_isIntegralHom_of_isBirational_of_isNormal (ν ∣_ U)
      (Y.isBirational_normalization_morphismRestrict hY U)

end AlgebraicGeometry
