/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.InertiaDiagram
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TopologicalInvarianceFundamental.Basic
public import StacksFrontier.RingTheory.Henselian.Pair.LocalRing
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AlgebraicClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ExtendedFiberGaloisAction

/-!
# The actual closed-point fundamental group of a henselian local ring

The existing henselian finite étale equivalence and the canonical extension
of a separably closed geometric-point field identify the residue Galois group
with the fundamental group at the actual closed geometric point. An explicit
residue-field isomorphism permits the original residue field to be retained.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (H : Type u) [CommRing H] [HenselianLocalRing H]

variable (k : Type u) [Field k] (e : IsLocalRing.ResidueField H ≃+* k)

/-- The original closed-point inclusion expressed through its actual residue isomorphism. -/
def henselianClosedPoint : Spec (.of k) ⟶ Spec (.of H) :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue H))

variable (C Ω : Type u) [Field C] [Field Ω]
  [Algebra k C] [IsSepClosure k C] [Algebra C Ω] [Algebra k Ω]
  [IsScalarTower k C Ω] [IsSepClosed Ω]

/-- The residue Galois group is the fundamental group at the actual extended
closed geometric point, using the prescribed residue isomorphism. -/
def henselianResidueGaloisEquivFundamentalGroup :
    Gal(C/k) ≃ₜ* π₁ᵉᵗ(ξ k Ω ≫ henselianClosedPoint H k e) := by
  have : ConnectedSpace (Spec (.of H)) := connectedSpace_spec_of_isLocalRing H
  let i : Spec (.of k) ≅ Spec (.of (IsLocalRing.ResidueField H)) :=
    Scheme.Spec.mapIso e.toCommRingCatIso.op
  have : (finiteEtaleBaseChange (henselianClosedPoint H k e)).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_isIso_comp i.hom
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue H)))
      (finiteEtaleBaseChange_isEquivalence_of_henselianPair H
        (IsLocalRing.maximalIdeal H) (henselianPair_maximalIdeal H))
  have : (pullback (henselianClosedPoint H k e)).IsEquivalence := by
    change ((equivStacks (Spec (.of H))).functor ⋙
      finiteEtaleBaseChange (henselianClosedPoint H k e) ⋙
      (equivStacks (Spec (.of k))).inverse).IsEquivalence
    infer_instance
  exact (absoluteGaloisToExtendedFiberAut k C Ω).trans
    (fundamentalGroupEquivOfPullbackEquivalence (henselianClosedPoint H k e) (ξ k Ω))

/-- The closed-point Galois comparison has the literal compatible field action.
The computation is retained at abstract ring and field structures. -/
theorem henselianResidueGaloisEquivFundamentalGroup_point
    (σ : Gal(C/k)) (ρ : Ω →+* Ω)
    (hρ : ρ.comp (algebraMap C Ω) = (algebraMap C Ω).comp σ.toRingHom)
    (X : FiniteEtale (Spec (.of H)))
    (x : (fiber (ξ k Ω ≫ henselianClosedPoint H k e)).obj X) :
    (fiberObjEquivHom (ξ k Ω ≫ henselianClosedPoint H k e) X
      ((henselianResidueGaloisEquivFundamentalGroup H k e C Ω σ).asIso.hom.app X x)).left =
      Spec.map (CommRingCat.ofHom ρ) ≫
        (fiberObjEquivHom (ξ k Ω ≫ henselianClosedPoint H k e) X x).left :=
  fundamentalGroupHom_point_of_point_action (henselianClosedPoint H k e) (ξ k Ω)
    (absoluteGaloisToExtendedFiberAut k C Ω σ) ρ
    (absoluteGaloisToExtendedFiberAut_point k C Ω σ ρ hρ) X x

end AlgebraicGeometry.FiniteEtale
