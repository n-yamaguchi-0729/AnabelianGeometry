/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ProperSourcePlaceInertia
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality

/-!
# Original open-curve place inertia lies in the actual proper kernel

The original place and normalization prime are retained under the original open immersion.
Naturality of the supplied generic Galois map reduces the claim to the proved full-inertia
vanishing on its proper compactification.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationCommAlgGaloisAction
attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

local instance placeKernelOpenDominant {X U : Scheme.{u}}
    [IsIntegral X] [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

/-- Every actual place inertia of the open curve lies in the kernel of its
actual map to the proper smooth compactification. -/
theorem genericPlaceInertia_le_proper_open_kernel
    {k : Type} [Field k] {X U : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsIntegral U]
    [Algebra k U.functionField]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (hbase : (U.fromSpecStalk (genericPoint U) ≫ j) ≫ c =
      Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)))
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (v : Place k U.functionField) :
    let _ : Algebra v.toValuationSubring Ω := Algebra.ofSubsemiring v.toValuationSubring
    let _ : IsScalarTower v.toValuationSubring U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal],
      genericPlaceInertia U v Q ≤
        (fundamentalGroupHom j (U.genericExtensionMorphism Ω)).toMonoidHom.ker := by
  intro algV tower Q hQ
  let F := U.functionField
  let p := U.fromSpecStalk (genericPoint U)
  have hbotAll := proper_fieldSource_place_inertia_image_eq_bot
    (Ω := Ω) c (p ≫ j) hbase v
  have hbot := @hbotAll Q hQ
  rw [genericPlaceInertia_eq_absoluteInertiaImage U v Q]
  rintro a ⟨σ, hσ, rfl⟩
  have hzero : fieldSourceAbsoluteGaloisHom F Ω (p ≫ j) σ = 1 := by
    have hmem : fieldSourceAbsoluteGaloisHom F Ω (p ≫ j) σ ∈
        (Q.inertia Gal(Ω/F)).map
          (fieldSourceAbsoluteGaloisHom F Ω (p ≫ j)).toMonoidHom := ⟨σ, hσ, rfl⟩
    rw [hbot] at hmem
    exact hmem
  rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
  have hpoint : (ξ F Ω ≫ p) ≫ j = ξ F Ω ≫ (p ≫ j) := Category.assoc _ _ _
  have hn := fieldSourceAbsoluteGaloisHom_naturality F F Ω j p (p ≫ j) hpoint σ
  have hres : σ.restrictScalars F = σ := by ext z; rfl
  rw [hres, hzero] at hn
  apply (continuousConjAut (eqToIso (congrArg fiber hpoint))).injective
  exact hn.trans (map_one _).symm

end EtaleFundamentalGroups.Inertia
