/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationClosureInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.GaloisCohomology.Topology.GaloisConjugation

/-! # Transport of wild inertia under a field closure equivalence -/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Inertia

open SchemeTheory

attribute [local instance] normalizationCommAlgGaloisAction

universe uA u

/-- The same ambient-field equivalence transports actual wild inertia at
the contracted original normalization prime. The common residue
characteristic and the proved full inertia formula determine the wild map. -/
theorem normalizationWild_map_autCongr
    (A : Type uA) (K Ω₀ Ω : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field Ω₀] [Field Ω]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K Ω₀] [Algebra A Ω₀] [IsScalarTower A K Ω₀] [IsGalois K Ω₀]
    [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    (e : Ω₀ ≃ₐ[K] Ω) (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal] :
    let eN : normalizationCommAlgCat A Ω₀ ≃ₐ[A] normalizationCommAlgCat A Ω :=
      (e.restrictScalars A).mapIntegralClosure
    let Q₀ : Ideal (normalizationCommAlgCat A Ω₀) := Q.comap eN.toRingHom
    let _ : Q₀.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective eN.toRingHom eN.surjective
    ((actualNormalizationWildSubgroup A K Ω₀ Q₀).map
        (actualNormalizationInertiaInclusion A K Ω₀ Q₀).hom').map
          (AlgEquiv.autCongr e).toMonoidHom =
      (actualNormalizationWildSubgroup A K Ω Q).map
        (actualNormalizationInertiaInclusion A K Ω Q).hom' := by
  intro eN Q₀ maximalQ₀
  have : Q₀.IsMaximal := maximalQ₀
  let i₀ : (actualNormalizationInertiaGroup A K Ω₀ Q₀).carrier →ₜ* Gal(Ω₀/K) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion A K Ω₀ Q₀).hom'
      continuous_toFun := continuous_subtype_val }
  let i : (actualNormalizationInertiaGroup A K Ω Q).carrier →ₜ* Gal(Ω/K) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion A K Ω Q).hom'
      continuous_toFun := continuous_subtype_val }
  let a : Gal(Ω₀/K) →ₜ* Gal(Ω/K) :=
    { toMonoidHom := (AlgEquiv.autCongr e).toMonoidHom
      continuous_toFun :=
        RamificationTheory.Field.absoluteGaloisGroup.algEquiv_autCongr_continuous e }
  have h₀ : i₀.toMonoidHom.range = Q₀.inertia Gal(Ω₀/K) := by
    apply Subgroup.ext
    intro γ
    constructor
    · rintro ⟨σ, rfl⟩
      exact σ.property
    · intro hγ
      exact ⟨⟨γ, hγ⟩, rfl⟩
  have h : i.toMonoidHom.range = Q.inertia Gal(Ω/K) := by
    apply Subgroup.ext
    intro γ
    constructor
    · rintro ⟨σ, rfl⟩
      exact σ.property
    · intro hγ
      exact ⟨⟨γ, hγ⟩, rfl⟩
  have hI : i₀.toMonoidHom.range.map a.toMonoidHom = i.toMonoidHom.range := by
    rw [h₀, h, normalizationCommAlg_inertia_eq_fractionFieldInertia (F := K) Q₀,
      normalizationCommAlg_inertia_eq_fractionFieldInertia (F := K) Q]
    exact normalizationInertia_map_autCongr A K Ω₀ Ω e Q
  exact actualNormalizationWildSubgroup_map_map_eq_of_inertiaRange_map
    A K Ω₀ Q₀ p A K Ω Q i₀ i a hI

end EtaleFundamentalGroups.Inertia
