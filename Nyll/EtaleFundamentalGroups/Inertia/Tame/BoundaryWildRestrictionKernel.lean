/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.ClosedNormalGeneratorRestriction
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildQuotient
public import Nyll.EtaleFundamentalGroups.Inertia.InertiaConjugateImage

/-!
# Restricting the original wild kernel using full inertia intersections

All conjugates of each original wild generator lie in the full inertia of an actual
translated normalization prime. Consequently full-inertia killing on an arbitrary covering
subgroup kills the original closed wild kernel. No normality of the covering subgroup or
prime restriction is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory SchemeTheory ProCGroups
open scoped Pointwise

namespace EtaleFundamentalGroups.Tame

universe u v w

attribute [local instance] Inertia.normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

/-- Full inertia intersections on the actual covering subgroup suffice to
kill the restriction of the original closed boundary-wild kernel. -/
theorem boundaryWildKernel_comap_le_ker_of_inertia_intersections
    (k F Ω : Type u) [Field k] [Field F] [Field Ω]
    [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p] [QuasiCompact p]
    {J : Type v} [Group J] [TopologicalSpace J] [CompactSpace J]
    {D : Type w} [Group D] [TopologicalSpace D] [T2Space D]
    (i : J →ₜ* π₁ᵉᵗ(ξ F Ω ≫ p)) (hi : Function.Injective i)
    (q : J →ₜ* D)
    (hN : boundaryWildKernel k F Ω c j p ≤ i.toMonoidHom.range)
    (hI : ∀ (x : X) (_hx : IsClosed ({x} : Set X)),
      let A := X.presheaf.stalk x
      let _ : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
      let _ : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
      let _ : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
      let _ : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
      ∀ (Q : Ideal (normalizationCommAlgCat A Ω)), Q.IsMaximal →
        (Q.inertia Gal(Ω/F)).map (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom ⊓
          i.toMonoidHom.range ≤ q.toMonoidHom.ker.map i.toMonoidHom) :
    (boundaryWildKernel k F Ω c j p).comap i.toMonoidHom ≤ q.toMonoidHom.ker := by
  apply closedNormalClosure_comap_le_ker_of_conjugates i hi q
  intro g s hs
  obtain ⟨x, hx, hb, hs⟩ := hs
  let A := X.presheaf.stalk x
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hle : normalizationWildImageAt k F Ω c j p x hx ≤
      (q.toMonoidHom.ker.map i.toMonoidHom).comap (MulAut.conj g).toMonoidHom := by
    change (⨆ Q : MaximalSpectrum (normalizationCommAlgCat A Ω),
      let : Q.asIdeal.IsMaximal := Q.isMaximal
      (Inertia.actualNormalizationWildSubgroup A F Ω Q.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp
          (Inertia.actualNormalizationInertiaInclusion A F Ω Q.asIdeal).hom')) ≤ _
    apply iSup_le
    intro Q
    have : Q.asIdeal.IsMaximal := Q.isMaximal
    rintro a ⟨τ, hτ, rfl⟩
    obtain ⟨σ, hσ⟩ := fieldSourceAbsoluteGaloisHom_surjective F Ω p g
    let Q' : Ideal (normalizationCommAlgCat A Ω) := σ • Q.asIdeal
    have hQ' : Q'.IsMaximal := by
      change (σ • Q.asIdeal).IsMaximal
      rw [Ideal.pointwise_smul_eq_comap]
      exact Ideal.comap_isMaximal_of_surjective
        (MulSemiringAction.toRingAut _ _ σ).symm.toRingHom
        (MulSemiringAction.toRingAut _ _ σ).symm.surjective
        (K := Q.asIdeal) (H := Q.isMaximal)
    apply hI x hx Q' hQ'
    constructor
    · rw [Inertia.inertia_smul_map]
      refine ⟨fieldSourceAbsoluteGaloisHom F Ω p τ.val,
        ⟨τ.val, τ.property, rfl⟩, ?_⟩
      have hσ' : (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom σ = g := hσ
      rw [hσ']
      rfl
    · apply hN
      apply (boundaryWildKernel_normal k F Ω c j p).conj_mem
      apply Subgroup.le_topologicalClosure
      apply Subgroup.subset_normalClosure
      refine ⟨x, hx, hb, ?_⟩
      exact (le_iSup (fun Q : MaximalSpectrum (normalizationCommAlgCat A Ω) =>
        let : Q.asIdeal.IsMaximal := Q.isMaximal
        (Inertia.actualNormalizationWildSubgroup A F Ω Q.asIdeal).map
          ((fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.comp
            (Inertia.actualNormalizationInertiaInclusion A F Ω Q.asIdeal).hom')) Q)
        ⟨τ, hτ, rfl⟩
  exact hle hs

end EtaleFundamentalGroups.Tame
