module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaPrimeIndependence
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaHom

/-! # Pointwise comparison with an arbitrary prime over the actual boundary -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

private theorem genericPlaceInertia_parameter_eq_of_prime_eq
    {K F Ω : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [Field Ω]
    (X : Scheme) [IsIntegral X] [Algebra F X.functionField]
    [Algebra X.functionField Ω] [Algebra F Ω] [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    (p : Place K F) [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    (R S : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    [R.IsMaximal] [S.IsMaximal] (h : R = S)
    (hsurj : Function.Surjective (algebraMap F X.functionField))
    (z : (primeToRootsSystem K K).inverseLimit) :
    genericPlaceInertiaHom X p R hsurj (placeInertiaConstantRootsEquiv K F Ω p R z) =
      genericPlaceInertiaHom X p S hsurj (placeInertiaConstantRootsEquiv K F Ω p S z) := by
  subst S
  rfl

/-- The actual inertia value at a transported prime has the canonical
abelian boundary parameter, at the same input root. -/
theorem boundaryPlaceInertiaHom_apply_of_maximal
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω] [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    (v : M.openBoundaryPlaces j)
    (R : Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω)) [R.IsMaximal]
    (hsurj : Function.Surjective (algebraMap F X.functionField))
    (z : (primeToRootsSystem K K).inverseLimit) :
    boundaryPlaceInertiaHom M j hj hfield Q v z =
      TopologicalAbelianization.mk _
        (genericPlaceInertiaHom X v.val R hsurj
          (placeInertiaConstantRootsEquiv K F Ω v.val R z)) := by
  classical
  let Q' := Function.update Q v R
  let : ∀ p, (Q' p).IsMaximal := by
    intro p
    by_cases h : p = v
    · subst p
      simpa only [Q', Function.update_self] using (inferInstance : R.IsMaximal)
    · simpa only [Q', Function.update_of_ne h] using (inferInstance : (Q p).IsMaximal)
  have hQ' : Q' v = R := Function.update_self v R Q
  refine (boundaryPlaceInertiaHom_independent_of_primes M j hj hfield Q Q' v z).trans ?_
  exact congrArg (TopologicalAbelianization.mk _)
    (genericPlaceInertia_parameter_eq_of_prime_eq X v.val (Q' v) R hQ' hsurj z)

end AnabelianGeometry.WeightFiltration
