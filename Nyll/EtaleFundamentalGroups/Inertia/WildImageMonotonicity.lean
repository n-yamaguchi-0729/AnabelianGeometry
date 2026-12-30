/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore

/-! # Wild inertia images under inclusion of inertia images -/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

open SchemeTheory ProCGroups

universe u v w u' v' w' h

variable (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L]
    (Q : Ideal (normalizationCommAlgCat A L).carrier) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]

variable {H : Type h} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H]

variable (A' : Type u') (K' : Type v') (L' : Type w')
    [CommRing A'] [IsDomain A'] [IsDiscreteValuationRing A']
    [Field K'] [Field L'] [Algebra A' K'] [IsFractionRing A' K']
    [Algebra K' L'] [Algebra A' L'] [IsScalarTower A' K' L'] [IsGalois K' L']
    (Q' : Ideal (normalizationCommAlgCat A' L').carrier) [Q'.IsMaximal]
    [CharP (IsLocalRing.ResidueField A') p]

include p

/-- Inclusion of actual continuous inertia images forces inclusion of their
native wild images in the same residue characteristic. This applies to an
actual covering inclusion without requiring surjectivity on inertia. -/
theorem actualNormalizationWildSubgroup_map_le_of_inertiaRange_le
    (f : (actualNormalizationInertiaGroup A K L Q).carrier →ₜ* H)
    (g : (actualNormalizationInertiaGroup A' K' L' Q').carrier →ₜ* H)
    (hI : f.toMonoidHom.range ≤ g.toMonoidHom.range) :
    (actualNormalizationWildSubgroup A K L Q).map f.toMonoidHom ≤
      (actualNormalizationWildSubgroup A' K' L' Q').map g.toMonoidHom := by
  have : CompactSpace (actualNormalizationInertiaGroup A K L Q).carrier :=
    actualNormalizationInertia_compactSpace A K L Q
  have : CompactSpace f.toMonoidHom.range :=
    Function.Surjective.compactSpace (ContinuousMonoidHom.rangeRestrict f).continuous
      f.toMonoidHom.rangeRestrict_surjective
  let r : f.toMonoidHom.range →ₜ* g.toMonoidHom.range :=
    { toMonoidHom := Subgroup.inclusion hI
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  have h := ProC.map_proCResidualCore_le_of_continuousMonoidHom
    (FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ)).hereditary r
  rw [actualNormalizationWildSubgroup_map_eq_rangeResidualCore A K L Q p f,
    actualNormalizationWildSubgroup_map_eq_rangeResidualCore A' K' L' Q' p g]
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨r a, h ⟨a, ha, rfl⟩, rfl⟩

end EtaleFundamentalGroups.Inertia
