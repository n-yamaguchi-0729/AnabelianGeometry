/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RetainedCandidateAllOpenTests
public import Nyll.AnabelianGeometry.CuspidalInertia.PrimaryBoundaryIntersection

/-!
# Original cusp intersection for retained metabelian candidates

All actual geometric cover tests are supplied by the retained-cover theorem. Compact cyclic
detection then produces a nonidentity intersection with one original primary cusp image. No
relative-test premise is introduced here.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups TopologicalSpace
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra SchemeTheory

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  placeConstantAmbientTower

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ]
    {C₀ X : Scheme} [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c₀ : C₀ ⟶ Spec (.of k))
    [IsProper c₀] [SmoothOfRelativeDimension 1 c₀] [GeometricallyIntegral c₀]
    (jX : X ⟶ C₀) [IsOpenImmersion jX]

variable
    [IsIntegral (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)] [IsNormalIntegral
      (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)] [IsLocallyNoetherian (Limits.pullback
      (specMap k κ) (jX ≫ c₀) : Scheme)]
    [ConnectedSpace (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)] [CompactSpace
      (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)]
    [Algebra κ ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField] [IsCurveOver κ
      ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField Ω] [IsSepClosure
      ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField Ω]
    [Algebra κ Ω] [IsScalarTower κ ((Limits.pullback (specMap k κ) (jX ≫ c₀) :
      Scheme)).functionField Ω]
    (M : CurveModel κ ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField)
    (jU : (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme) ⟶ M.C) [IsOpenImmersion jU]
    [QuasiCompact jU] [QuasiSeparated jU]
    (hjU : DenseRange jU)
    (hfield : algebraMap ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField
      ((Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme)).functionField =
      (jU.denseFieldMap hjU).comp M.ffEquiv.toRingHom)
    (hUbase : jU ≫ M.toBase = Limits.pullback.fst (specMap k κ) (jX ≫ c₀))
    (Qfamily : ∀ p : M.openBoundaryPlaces jU,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [hQfamily : ∀ p, (Qfamily p).IsMaximal]

local notation "retainedPoint" =>
  Scheme.genericExtensionMorphism (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme) Ω

include hjU hfield hUbase in
/-- An original metabelian roots candidate with cyclotomic arithmetic
normalizer intersects one original primary inertia image nontrivially. -/
theorem retainedCandidate_nontrivial_primary_inertia_intersection
    (p : ℕ) [Fact p.Prime]
    {Q B : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (π : π₁ᵉᵗ(retainedPoint) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom)
    (β : π₁ᵉᵗ(retainedPoint ≫ Limits.pullback.snd (specMap k κ) (jX ≫ c₀)) →ₜ* B)
    (hβsurj : Function.Surjective β) (qB : B →ₜ* Gal(κ/k))
    (hβ : ∀ γ, qB (β γ) =
      arithmeticFundamentalGroupHom k κ (jX ≫ c₀)
        (retainedPoint ≫ Limits.pullback.snd (specMap k κ) (jX ≫ c₀)) γ)
    (ι : MaxSolvQuot Q 2 →ₜ* B) (hι : Function.Injective ι)
    (hdiagram : ∀ g : π₁ᵉᵗ(retainedPoint),
      β (fundamentalGroupHom (Limits.pullback.snd (specMap k κ) (jX ≫ c₀)) retainedPoint g) =
        ι (toMaxSolvQuot Q 2 (π g)))
    (psi : (primeToRootsSystem κ κ).inverseLimit →* MaxSolvQuot Q 2)
    (z : TopologicalAbelianization Q)
    (hgen : (Subgroup.zpowers z).topologicalClosure =
      ((metabelianAbelianProjection Q).toMonoidHom.comp psi).range)
    (J : ClosedSubgroup B)
    (hN : IsOpen ((Subgroup.normalizer (J : Set B)).map qB.toMonoidHom : Set Gal(κ/k)))
    (hcycl : ∀ γ ∈ Subgroup.normalizer (J : Set B), ∀ t,
      ι (psi (primeToRootsCoefficientMap κ κ (qB γ).toRingHom t)) =
        γ * ι (psi t) * γ⁻¹)
    (hz : z ≠ 1) :
    let A := (TopologicalAbelianization.mkₜ Q).comp π
    ∃ (q : M.openBoundaryPlaces jU) (y : TopologicalAbelianization Q), y ≠ 1 ∧
      y ∈ (Subgroup.zpowers z).topologicalClosure ∧
      y ∈ (genericPlaceInertia
        (Limits.pullback (specMap k κ) (jX ≫ c₀) : Scheme) q.val (Qfamily q)).map
          A.toMonoidHom := by
  intro A
  let : TotallyDisconnectedSpace (TopologicalAbelianization Q) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator Q) (Subgroup.isClosed_closedCommutator Q)
  have htest := retainedCandidate_all_open_abelian_relative_tests
    k κ c₀ jX M jU hjU hfield hUbase Qfamily p π hπ β hβsurj qB hβ
    ι hι hdiagram psi z hgen J hN hcycl
  exact exists_nontrivial_boundary_image_intersection_of_relative_tests
    M jU hjU hfield Qfamily A z hz htest

end AnabelianGeometry.WeightFiltration
