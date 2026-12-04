module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameCurveWeightRank
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimeToCharInertiaKernel

/-!
# The rank-test kernel is the original inertia weight

The canonical tame comparison carries the actual closed span of the boundary inertia images
to the kernel used in the tame rank test. This uses the geometric definition of the weight,
independently of its intrinsic arithmetic recognition.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Under the original tame comparison, membership in the compactification kernel
is exactly membership in the closed span of the actual boundary inertia images. -/
theorem tame_compactification_kernel_mem_iff_boundaryInertia
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω))
    let xi := η ≫ X.fromSpecStalk (genericPoint X)
    ∀ z : AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)),
      tameAbelianProPLinearEquiv M.toBase j p hp xi (Additive.ofMul z) ∈
          (tameCompactificationLinearMap M j p hp xi).ker ↔
        z ∈ (⨆ v : M.openBoundaryPlaces j,
          (genericPlaceInertia X v.val (Q v)).map
            (AbelianProPQuotient.mk p
              (Aut (FiniteEtale.fiber xi))).toMonoidHom).topologicalClosure := by
  intro η xi z
  rw [← compactificationAbelianProP_ker_eq_boundaryInertia_closure M j hj p hp hfield Q]
  let E := tameAbelianProPLinearEquiv M.toBase j p hp xi
  change (AbelianProPQuotient.mapLinear p (Aut (FiniteEtale.fiber xi))
      (FiniteEtale.fundamentalGroupHom j xi)) (E.symm (E (Additive.ofMul z))) = 0 ↔ _
  rw [E.symm_apply_apply]
  rfl

end AnabelianGeometry.WeightFiltration
