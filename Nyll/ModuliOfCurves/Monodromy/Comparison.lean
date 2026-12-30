/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-!
# Comparing geometric groups in two models of a family

An isomorphism over the base identifies the fibers, and thereby the actual
maximal pro-p quotients, with the geometric point transported by the given
isomorphism. It suffices to check connectedness in one model.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Monodromy

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale (fiber fundamentalGroupEquivOfPullbackEquivalence)
open ProCGroups ProCGroups.ProC

universe u

variable {S T : Scheme.{u}} (b : T ⟶ S) {X Y : Over S} (e : X ≅ Y)

/-- Identify the two fibers by the specified isomorphism over the base. -/
def compareFibers : pullback b X.hom ≅ pullback b Y.hom :=
  asIso (pullback.map b X.hom b Y.hom (𝟙 _) e.hom.left (𝟙 _)
    ((Category.comp_id b).trans (Category.id_comp b).symm)
    ((Category.comp_id _).trans (Over.w e.hom).symm))

theorem compareFibers_snd :
    (compareFibers b e).hom ≫ pullback.snd b Y.hom = pullback.snd b X.hom ≫ e.hom.left :=
  pullback.lift_snd _ _ _

variable [ConnectedSpace ↑(pullback b Y.hom : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ pullback b X.hom)

/-- The actual change of model on the fundamental groups of the fibers. -/
def compareGroups :
    Aut (fiber z) ≃ₜ* Aut (fiber (z ≫ (compareFibers b e).hom)) := by
  let h := (compareFibers b e).hom
  let : ConnectedSpace ↑(pullback b X.hom : Scheme) :=
    h.homeomorph.connectedSpace_iff.mpr inferInstance
  let : (finiteEtaleBaseChange h).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_of_isIso h
  let : (FiniteEtale.pullback h).IsEquivalence := by
    unfold FiniteEtale.pullback
    infer_instance
  exact fundamentalGroupEquivOfPullbackEquivalence h z

/-- The comparison descends to the maximal pro-p quotients. -/
def compareProP (p : ℕ) [Fact p.Prime] :
    let w := z ≫ (compareFibers b e).hom
    Aut (fiber z) ⧸ proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber z)) ≃ₜ*
    Aut (fiber w) ⧸ proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber w)) := by
  let : ConnectedSpace ↑(pullback b X.hom : Scheme) :=
    (compareFibers b e).hom.homeomorph.connectedSpace_iff.mpr inferInstance
  exact residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
    (compareGroups b e z)

end Nyll.ModuliOfCurves.Monodromy
