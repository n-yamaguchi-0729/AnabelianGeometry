/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricFrobeniusCosetPresentation
public import Nyll.AnabelianGeometry.FiniteField.PointSections.OpenGeometricSectionReconstruction
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionTransport
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The same marked map preserves the native geometric Frobenius set

Construct the literal curve models on the two original compactifications
and apply the proved section criterion to the given marked mixed map. The
actual full sections are transported first; only then are their Frobenius
values abelianized. Hence the map preserving the native finite coset union
is exactly the abelianization of the same induced full first-quotient map.
No correspondence between the boundary cosets is supplied as an assumption.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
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

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he

include hpSigma hpq in
omit [IsNormalIntegral C₁] [IsNormalIntegral C₂]
  [GeometricallyIntegral c₁] [GeometricallyIntegral c₂] in
/-- The geometric-section criterion for the original schemes and native
generic points, with both literal curve models constructed internally. -/
theorem original_isGeometric_transport_iff_of_markedSigma
    (G : OpenSubgroup Gal(κ/k))
    (s : ArithmeticSection (arithmeticFirstProjection π₁) G) :
    s.IsGeometric j₁ Ω₁ (arithmeticFirstMk (π₁).toMonoidHom.ker) ↔
      (s.transport e₁ he₁).IsGeometric j₂ Ω₂ (arithmeticFirstMk (π₂).toMonoidHom.ker) := by
  have : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  have : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  have : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  have : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  let : Algebra k C₁.functionField := (baseToFunctionField c₁).toAlgebra
  let : Algebra k C₂.functionField := (baseToFunctionField c₂).toAlgebra
  let M₁ := CurveModel.ofSmoothProperCurve c₁
  let M₂ := CurveModel.ofSmoothProperCurve c₂
  let jM₁ : U₁ ⟶ M₁.C := j₁
  let jM₂ : U₂ ⟶ M₂.C := j₂
  have : IsOpenImmersion jM₁ := inferInstanceAs (IsOpenImmersion j₁)
  have : IsOpenImmersion jM₂ := inferInstanceAs (IsOpenImmersion j₂)
  have : QuasiCompact jM₁ := inferInstanceAs (QuasiCompact j₁)
  have : QuasiCompact jM₂ := inferInstanceAs (QuasiCompact j₂)
  have : QuasiSeparated jM₁ := inferInstanceAs (QuasiSeparated j₁)
  have : QuasiSeparated jM₂ := inferInstanceAs (QuasiSeparated j₂)
  let b := Spec.algebraMap k κ
  have : ConnectedSpace ↑(Limits.pullback b (jM₁ ≫ M₁.toBase)) :=
    GeometricallyConnected.geometrically_connectedSpace b
      (Limits.pullback.snd b (j₁ ≫ c₁)) (Limits.pullback.fst b (j₁ ≫ c₁))
      (IsPullback.of_hasPullback b (j₁ ≫ c₁)).flip
  have : ConnectedSpace ↑(Limits.pullback b (jM₂ ≫ M₂.toBase)) :=
    GeometricallyConnected.geometrically_connectedSpace b
      (Limits.pullback.snd b (j₂ ≫ c₂)) (Limits.pullback.fst b (j₂ ≫ c₂))
      (IsPullback.of_hasPullback b (j₂ ≫ c₂)).flip
  exact isGeometric_transport_iff_of_markedSigma_openSubgroup
    k κ M₁ M₂ jM₁ jM₂ sigma p hpSigma q hpq e he G s

include hpSigma hpq in
omit [IsNormalIntegral C₁] [IsNormalIntegral C₂]
  [GeometricallyIntegral c₁] [GeometricallyIntegral c₂] in
/-- The actual geometric Frobenius-value sets are carried by the
abelianization of the same first map induced by the original marked map. -/
theorem image_geometricAbelianizedFrobeniusValues_of_markedSigma [Fintype k] :
    TopologicalAbelianization.congr e₁ '' geometricAbelianizedFrobeniusValues k κ Ω₁ c₁ j₁ =
      geometricAbelianizedFrobeniusValues k κ Ω₂ c₂ j₂ := by
  let Fr : (⊤ : OpenSubgroup Gal(κ/k)) :=
    ⟨FiniteField.frobeniusAlgEquivOfAlgebraic k κ, by trivial⟩
  apply Set.ext
  intro b
  constructor
  · rintro ⟨a, ⟨s, hs, hsa⟩, hab⟩
    refine ⟨s.transport e₁ he₁,
      (original_isGeometric_transport_iff_of_markedSigma
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he ⊤ s).mp hs, ?_⟩
    exact (TopologicalAbelianization.congr_apply_mk e₁ (s.hom Fr)).symm.trans
      ((congrArg (TopologicalAbelianization.congr e₁) hsa).trans hab)
  · rintro ⟨t, ht, htb⟩
    let S := transportEquiv e₁ he₁ (G := (⊤ : OpenSubgroup Gal(κ/k)))
    let s := S.symm t
    have hst : s.transport e₁ he₁ = t := S.apply_symm_apply t
    have hs : s.IsGeometric j₁ Ω₁ (arithmeticFirstMk (π₁).toMonoidHom.ker) := by
      apply (original_isGeometric_transport_iff_of_markedSigma
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he ⊤ s).mpr
      rw [hst]
      exact ht
    refine ⟨TopologicalAbelianization.mk _ (s.hom Fr), ⟨s, hs, rfl⟩, ?_⟩
    rw [TopologicalAbelianization.congr_apply_mk]
    have hvalue : e₁ (s.hom Fr) = t.hom Fr :=
      congrArg (fun r : ArithmeticSection (arithmeticFirstProjection π₂) ⊤ => r.hom Fr) hst
    exact (congrArg (TopologicalAbelianization.mk _) hvalue).trans htb

include hpSigma hpq in
omit [GeometricallyIntegral c₁] [GeometricallyIntegral c₂] in
/-- The native finite unions of full boundary-inertia cosets and actual
interior values are transported by that same map, before any classification
or matching of their individual components. -/
theorem image_finite_geometricFrobeniusCosetPresentation_of_markedSigma [Fintype k] :
    TopologicalAbelianization.congr e₁ ''
      (interiorAbelianizedFrobeniusValues k κ Ω₁ c₁ j₁ ∪
        ⋃ P : RationalBoundaryPointOfOpen k c₁ j₁,
          CuspCosetGeometry.coset (rationalFirstCoverAbelianFrobenius k κ Ω₁ c₁ j₁ P.val)
            (rationalFirstCoverAbelianInertia k κ Ω₁ c₁ j₁ P.val)) =
      interiorAbelianizedFrobeniusValues k κ Ω₂ c₂ j₂ ∪
        ⋃ P : RationalBoundaryPointOfOpen k c₂ j₂,
          CuspCosetGeometry.coset (rationalFirstCoverAbelianFrobenius k κ Ω₂ c₂ j₂ P.val)
            (rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ P.val) := by
  rw [← geometricAbelianizedFrobeniusValues_finite_coset_presentation,
    ← geometricAbelianizedFrobeniusValues_finite_coset_presentation]
  exact image_geometricAbelianizedFrobeniusValues_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he

end AnabelianGeometry.FiniteField
