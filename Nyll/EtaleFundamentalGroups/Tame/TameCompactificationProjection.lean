/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorStalkInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-!
# The actual tame-to-compactification projection

Full original stalk inertia dies in the fundamental group of the ambient normal curve.
Naturality therefore kills each original boundary wild image under the actual
compactification map, which descends through the original tame quotient. The resulting
surjection retains every etale representative.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale SchemeTheory TopologicalSpace

namespace EtaleFundamentalGroups.Tame

universe u

local instance compactificationOpenDominant {X U : Scheme.{u}}
    [IsIntegral X] [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
attribute [local instance] Inertia.normalizationCommAlgGaloisAction

variable {k : Type u} [Field k] {X U : Scheme.{u}}
  [IsIntegral X] [IsNormalIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

/-- Every original boundary wild image is killed by the actual open immersion
map to the ambient normal curve, in arbitrary characteristic. -/
theorem normalizationWildImageAt_le_compactification_ker
    (x : X) (hx : IsClosed ({x} : Set X)) :
    normalizationWildImageAt k U.functionField (SeparableClosure U.functionField)
      c j (U.fromSpecStalk (genericPoint U)) x hx ≤
      (fundamentalGroupHom j
        (U.genericExtensionMorphism (SeparableClosure U.functionField))).toMonoidHom.ker := by
  let F := U.functionField
  let Ω := SeparableClosure F
  let p := U.fromSpecStalk (genericPoint U)
  let A := X.presheaf.stalk x
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let : Algebra A F := genericFieldSourceStalkAlgebra (L := F) (p ≫ j) x
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (L := F) (p ≫ j) x
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  change (⨆ Q : MaximalSpectrum (normalizationCommAlgCat A Ω),
    let : Q.asIdeal.IsMaximal := Q.isMaximal
    (Inertia.actualNormalizationWildSubgroup A F Ω Q.asIdeal).map
      ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp
        (Inertia.actualNormalizationInertiaInclusion A F Ω Q.asIdeal).hom')) ≤ _
  apply iSup_le
  intro Q
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  rintro γ ⟨σ, _hσ, rfl⟩
  have hbotAll := Inertia.genericFieldSourceStalk_inertia_image_eq_bot F Ω (p ≫ j) x
  have hbot := @hbotAll Q.asIdeal Q.isMaximal
  let τ : Gal(Ω/F) := σ.val
  have hτ : τ ∈ Q.asIdeal.inertia Gal(Ω/F) := σ.property
  have hzero : fieldSourceAbsoluteGaloisHom F Ω (p ≫ j) τ = 1 := by
    have hmem : fieldSourceAbsoluteGaloisHom F Ω (p ≫ j) τ ∈
        (Q.asIdeal.inertia Gal(Ω/F)).map
          (fieldSourceAbsoluteGaloisHom F Ω (p ≫ j)).toMonoidHom :=
      ⟨τ, hτ, rfl⟩
    exact (Subgroup.eq_bot_iff_forall _).mp hbot _ hmem
  have hpoint : (ξ F Ω ≫ p) ≫ j = ξ F Ω ≫ (p ≫ j) := Category.assoc _ _ _
  have hn := fieldSourceAbsoluteGaloisHom_naturality F F Ω j p (p ≫ j) hpoint τ
  have hres : τ.restrictScalars F = τ := by ext a; rfl
  rw [hres, hzero] at hn
  apply (continuousConjAut (eqToIso (congrArg fiber hpoint))).injective
  exact hn.trans (map_one _).symm

/-- The original compactification map descends to the actual tame group. -/
def tameCompactificationProjection :
    π₁ᵗ(c, j, U.genericExtensionMorphism (SeparableClosure U.functionField)) →ₜ*
      π₁ᵉᵗ(U.genericExtensionMorphism (SeparableClosure U.functionField) ≫ j) :=
  tameLift c j (fundamentalGroupHom j
    (U.genericExtensionMorphism (SeparableClosure U.functionField)))
    (fun x hx _ _γ hγ => normalizationWildImageAt_le_compactification_ker c j x hx hγ)

/-- The tame projection retains the original etale compactification map. -/
@[simp] theorem tameCompactificationProjection_apply_projection
    (γ : π₁ᵉᵗ(U.genericExtensionMorphism (SeparableClosure U.functionField))) :
    tameCompactificationProjection c j
      (tameProjection c j
        (U.genericExtensionMorphism (SeparableClosure U.functionField)) γ) =
      fundamentalGroupHom j
        (U.genericExtensionMorphism (SeparableClosure U.functionField)) γ :=
  tameLift_projection c j _ _ γ

/-- The actual tame-to-compactification projection is surjective. -/
theorem tameCompactificationProjection_surjective [IsLocallyNoetherian X] :
    Function.Surjective (tameCompactificationProjection c j) := by
  intro a
  obtain ⟨γ, hγ⟩ := fundamentalGroupHom_surjective_of_isOpenImmersion j
    (U.genericExtensionMorphism (SeparableClosure U.functionField)) a
  exact ⟨tameProjection c j
    (U.genericExtensionMorphism (SeparableClosure U.functionField)) γ,
    (tameCompactificationProjection_apply_projection c j γ).trans hγ⟩

end EtaleFundamentalGroups.Tame
