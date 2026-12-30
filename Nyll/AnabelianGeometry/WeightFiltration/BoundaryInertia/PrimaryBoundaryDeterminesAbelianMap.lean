module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveGenusZeroBoundaryGeneration
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotient
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaMap

/-! # Actual primary abelian maps are determined by their cusp parameters -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (M : CurveModel K F)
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

/-- The actual primary abelian maps of a genus-zero curve agree if their
evaluations agree on the literal common-roots parametrization of each cusp. -/
theorem continuousMonoidHom_eq_of_proP_boundary_parameters
    (hg : genusFF K F = 0)
    (p : ℕ) [Fact p.Prime] {A : Type*} [Monoid A] [TopologicalSpace A] [T2Space A] :
    let G := Aut (FiniteEtale.fiber (Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
      ≫ X.fromSpecStalk (genericPoint X)))
    let R := proCResidualCore (FiniteGroupClass.pGroup p) G
    let q := ContinuousMonoidHom.quotientMk R
    let qAb := TopologicalAbelianization.map q
    ∀ f g : TopologicalAbelianization (G ⧸ R) →ₜ* A,
      (∀ (v : M.openBoundaryPlaces j) (t : (primeToRootsSystem K K).inverseLimit),
        f (qAb (boundaryPlaceInertiaHom M j hj hfield Q v t)) =
          g (qAb (boundaryPlaceInertiaHom M j hj hfield Q v t))) → f = g := by
  intro G R q qAb f g h
  have hcomp : f.comp qAb = g.comp qAb := by
    apply continuousMonoidHom_eq_of_boundaryInertia_of_genus_zero M j hj hfield Q hg
    intro v a ha
    have hab : TopologicalAbelianization.mk G a ∈
        (boundaryPlaceInertiaHom M j hj hfield Q v).toMonoidHom.range :=
      (boundaryPlaceInertiaHom_range M j hj hfield Q v).symm ▸ ⟨a, ha, rfl⟩
    obtain ⟨t, ht⟩ := hab
    change f (qAb (TopologicalAbelianization.mk G a)) =
      g (qAb (TopologicalAbelianization.mk G a))
    exact (congrArg (fun z => f (qAb z)) ht).symm.trans
      ((h v t).trans (congrArg (fun z => g (qAb z)) ht))
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk (G ⧸ R) a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R w
  exact DFunLike.congr_fun hcomp (TopologicalAbelianization.mk G x)

end AnabelianGeometry.WeightFiltration
