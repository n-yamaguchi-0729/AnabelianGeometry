/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ActualAbsoluteTameCharZero
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsProcyclic
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildCharZero

/-! # Procyclic inertia at the original closed-point stalk -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory NeronModelInfra
open EtaleFundamentalGroups

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationInertiaImageAction

/-- Over a characteristic-zero base, the same prime of the original stalk normalization
has a topological inertia generator in the original fundamental group. -/
theorem closedPointStalkInertia_eq_topologicalClosure_zpowers_of_charZero
    {k : Type u} [Field k] [CharZero k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j] (x : X) (hx : IsClosed ({x} : Set X))
    (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
    (g : Spec (.of K) ⟶ U) [IsDominant g] [IsPreimmersion g] :
    let : IsDominant j := j.isDominant_of_isOpenImmersion
    let A := X.presheaf.stalk x
    let : Algebra A K := genericFieldSourceStalkAlgebra (g ≫ j) x
    let : IsFractionRing A K := genericFieldSourceStalk_isFractionRing (g ≫ j) x
    let : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra
    let : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (integralClosure A Ω)) [Q.IsMaximal],
      ∃ z : π₁ᵉᵗ(Spec.algebraMap K Ω ≫ g),
        (Subgroup.zpowers z).topologicalClosure =
          (Q.inertia Gal(Ω/K)).map (fieldSourceAbsoluteGaloisHom K Ω g).toMonoidHom := by
  intro hDom A hAK hFrac hAΩ hTower Q hQ
  let : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let : Algebra k A := stalkAlgebra c x
  let κ := IsLocalRing.ResidueField A
  let : CharZero κ := charZero_of_injective_ringHom
    ((IsLocalRing.residue A).comp (algebraMap k A)).injective
  let Q' : Ideal (normalizationCommAlgCat A Ω).carrier := Q
  let : Q'.IsMaximal := hQ
  let E := nativeSeparableResidueField κ (normalizationResidueFieldObject A Ω Q')
    (normalizationResidueFieldAlgebra A Ω Q')
  let S := primeToRootsSystem κ E.α
  let I := (actualNormalizationInertiaGroup A K Ω Q').carrier
  let : TopologicalSpace I :=
    inferInstanceAs (TopologicalSpace (actualNormalizationInertiaGroup A K Ω Q').carrier)
  let e : I ≃ₜ* S.inverseLimit := actualAbsoluteTameCharacterEquivOfCharZero A K Ω Q'
  let q := fieldSourceAbsoluteGaloisHom K Ω g
  let f : I →ₜ* π₁ᵉᵗ(Spec.algebraMap K Ω ≫ g) :=
    { toMonoidHom := q.toMonoidHom.comp (actualNormalizationInertiaInclusion A K Ω Q').hom'
      continuous_toFun := q.continuous.comp continuous_subtypeVal }
  let r := f.comp (ContinuousMonoidHom.ofClass e.symm)
  obtain ⟨t, ht⟩ := primeToRoots_exists_topological_generator κ E.α
  refine ⟨r t, (topologicalClosure_zpowers_image_eq_range r t ht).trans ?_⟩
  have hf : f.toMonoidHom.range = (Q.inertia Gal(Ω/K)).map q.toMonoidHom := by
    change (q.toMonoidHom.comp (Q.inertia Gal(Ω/K)).subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← hf]
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨e.symm s, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e a, congrArg f (e.symm_apply_apply a)⟩

end EtaleFundamentalGroups.Inertia
