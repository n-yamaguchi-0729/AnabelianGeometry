module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaGeneration
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.GenusZeroFundamentalGroup

/-!
# Boundary inertia generates the actual genus-zero abelianization

The actual proper genus-zero fundamental group is trivial. Consequently, the existing
calculation of the compactification kernel identifies the closed span of original boundary
inertia images with the entire original topological abelianization. Continuous maps out of
it are therefore determined on actual inertia. This supplies the geometric generation step
for a scalar action proved on each boundary subgroup.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]

local notation "ξ" =>
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
    X.fromSpecStalk (genericPoint X)

local notation "G" => Aut (FiniteEtale.fiber ξ)

include hj hfield in
/-- All original boundary inertia images generate the full topological abelianization
when the proper compactification has genus zero. -/
theorem boundaryInertia_abelian_closure_eq_top_of_genus_zero
    (hg : genusFF K F = 0) :
    (⨆ v : M.openBoundaryPlaces j,
      (genericPlaceInertia X v.val (Q v)).map
        (TopologicalAbelianization.mk G)).topologicalClosure = ⊤ := by
  rw [← compactificationAbelianization_ker_eq_boundaryInertia_closure
    M j hj hfield Q]
  let : Subsingleton (Aut (FiniteEtale.fiber (ξ ≫ j))) :=
    GeometricFundamentalGroup.subsingleton_fundamentalGroup_of_genus_zero M hg (ξ ≫ j)
  let : Subsingleton (TopologicalAbelianization (Aut (FiniteEtale.fiber (ξ ≫ j)))) :=
    ⟨fun a b => by
      obtain ⟨a', rfl⟩ := TopologicalAbelianization.surjective_mk _ a
      obtain ⟨b', rfl⟩ := TopologicalAbelianization.surjective_mk _ b
      rw [Subsingleton.elim a' b']⟩
  apply top_unique
  intro a _
  exact Subsingleton.elim _ _

include hj hfield in
/-- Continuous homomorphisms from the original genus-zero abelianization agree globally
once they agree on every original boundary inertia image. -/
theorem continuousMonoidHom_eq_of_boundaryInertia_of_genus_zero
    (hg : genusFF K F = 0)
    {A : Type*} [Monoid A] [TopologicalSpace A] [T2Space A]
    (f g : TopologicalAbelianization G →ₜ* A)
    (hfg : ∀ v : M.openBoundaryPlaces j, ∀ a ∈ genericPlaceInertia X v.val (Q v),
      f (TopologicalAbelianization.mk G a) = g (TopologicalAbelianization.mk G a)) :
    f = g := by
  let J : Subgroup (TopologicalAbelianization G) :=
    ⨆ v : M.openBoundaryPlaces j,
      (genericPlaceInertia X v.val (Q v)).map (TopologicalAbelianization.mk G)
  have hle : J ≤ f.toMonoidHom.eqLocus g.toMonoidHom := by
    apply iSup_le
    intro v a ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact hfg v b hb
  have hclosed : IsClosed ((f.toMonoidHom.eqLocus g.toMonoidHom :
      Subgroup (TopologicalAbelianization G)) : Set (TopologicalAbelianization G)) :=
    isClosed_eq f.continuous_toFun g.continuous_toFun
  have hle' := J.topologicalClosure_minimal hle hclosed
  have htop : J.topologicalClosure = ⊤ :=
    boundaryInertia_abelian_closure_eq_top_of_genus_zero M j hj hfield Q hg
  rw [htop] at hle'
  apply ContinuousMonoidHom.ext
  intro a
  exact hle' (Subgroup.mem_top a)

end AnabelianGeometry.WeightFiltration
