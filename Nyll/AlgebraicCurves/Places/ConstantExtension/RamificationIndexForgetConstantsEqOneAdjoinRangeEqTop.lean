/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Mathlib.RingTheory.DedekindDomain.Different
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameMultiplicativeGroup.AwayUnramified
import StacksFrontier.RingTheory.DedekindDomain.UnramifiedTraceDual

import Nyll.AlgebraicCurves.Places.Restriction.EqComapEq
import Nyll.AlgebraicCurves.Places.Residue.ResidueFieldEqCompositum

/-!
# Unramified extensions of constants

For a finite field of constants use the Stacks unramified point theorem
on the valuation ring. For arbitrary separable algebraic constants it suffices
to find one simple constant layer containing a uniformizer upstairs.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top

noncomputable section

open IntermediateField AlgebraicCurve Polynomial

attribute [local instance 0] AlgebraicCurve.Place.valuationSubringAlgebra

namespace S28CF

section FiniteLayer

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

omit [FiniteDimensional F L] [Algebra.IsSeparable F L] in
theorem isScalarTower_valuationSubring (v : Place K F) :
    IsScalarTower K v.toValuationSubring L :=
  IsScalarTower.of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply K F L a

omit [FiniteDimensional F L] [Algebra.IsSeparable F L] in
private theorem unramifiedPoint (v : Place K F) (E : IntermediateField K L)
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (gen : IntermediateField.adjoin F (Set.range E.val) = ⊤) :
    Algebra.FormallyUnramified v.toValuationSubring (Place.integralClosureAt L v) := by
  have : IsScalarTower K v.toValuationSubring L := isScalarTower_valuationSubring v
  have : IsScalarTower v.toValuationSubring F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified K E := Algebra.FormallyUnramified.of_isSeparable K E
  exact AlgebraicGeometry.TameMultiplicativeGroup.formallyUnramified_integralClosure_of_point
    (Rf := v.toValuationSubring) (K'' := F) E.val gen

omit [FiniteDimensional F L] [Algebra.IsSeparable F L] in
private theorem simplePoint {α : L} (hα : IsIntegral K α) (sep : (minpoly K α).Separable)
    (gen : Algebra.adjoin F ({α} : Set L) = ⊤) (v : Place K F) :
    Algebra.FormallyUnramified v.toValuationSubring (Place.integralClosureAt L v) := by
  let E := K⟮α⟯
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hα
  have : Algebra.IsSeparable K E :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr sep
  apply unramifiedPoint v E
  have le : Algebra.adjoin F ({α} : Set L) ≤
      (IntermediateField.adjoin F (Set.range E.val)).toSubalgebra := by
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    exact IntermediateField.subset_adjoin F _ ⟨⟨α, IntermediateField.mem_adjoin_simple_self K α⟩,
      rfl⟩
  rw [gen] at le
  exact top_unique fun x _ => le (show x ∈ (⊤ : Subalgebra F L) from Algebra.mem_top)

theorem differentIdeal_integralClosureAt_eq_top
    {α : L} (hα : IsIntegral K α) (hsep : (minpoly K α).Separable)
    (htop : Algebra.adjoin F ({α} : Set L) = ⊤) (v : Place K F) :
    differentIdeal v.toValuationSubring (Place.integralClosureAt L v) = ⊤ := by
  have : IsScalarTower v.toValuationSubring F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified v.toValuationSubring (Place.integralClosureAt L v) :=
    simplePoint hα hsep htop v
  exact differentIdeal_eq_top_of_forall_isUnramifiedAt v.toValuationSubring F L
    (Place.integralClosureAt L v) (by intro p hp; infer_instance)

private theorem unramifiedIndex (W : Place K L) (v : Place K F) (over : W.restrict F = v)
    [Algebra.FormallyUnramified v.toValuationSubring (Place.integralClosureAt L v)] :
    W.ramificationIndex F = 1 := by
  let p := Place.fiberCenter L v over
  have : p.asIdeal.IsPrime := p.isPrime
  have : p.asIdeal.LiesOver (IsLocalRing.maximalIdeal v.toValuationSubring) :=
    Place.fiberCenter_liesOver over
  exact (Place.ramificationIndex_eq_ramificationIdx_fiberCenter v over).trans
    (Ideal.ramificationIdx_eq_one p.asIdeal v.toValuationSubring)

theorem ramificationIndex_eq_one_finiteLayer
    {α : L} (hα : IsIntegral K α) (hsep : (minpoly K α).Separable)
    (htop : Algebra.adjoin F ({α} : Set L) = ⊤) (W : Place K L) :
    W.ramificationIndex F = 1 := by
  have : Algebra.FormallyUnramified (W.restrict F).toValuationSubring
      (Place.integralClosureAt L (W.restrict F)) := simplePoint hα hsep htop _
  exact unramifiedIndex W (W.restrict F) rfl

end FiniteLayer

section Reduction

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
  [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
  [Algebra K F] [Algebra F F'] [IsScalarTower K F F']

open _root_.AlgebraicCurves.Places.Proofs
open PlaceResidueFieldCompositum.AlgebraicCurve.Place.ResidueCompositumAux
open Place_eq_of_comap_eq_of_forall_mem_nonunits_iff.AlgebraicCurve.ValLoc

private theorem fromLayer [Algebra.IsIntegral F F'] (U : Place K F')
    (L : IntermediateField F F') [Algebra.IsIntegral F L] [Algebra.IsIntegral L F']
    [IsScalarTower K L F']
    (unramified : (U.restrict L).ramificationIndex F = 1)
    (t : L) (uniform : U.ord (t : F') = 1) : U.ramificationIndex F = 1 := by
  have index := U.ramificationIndex_eq_one_of_ord_algebraMap_eq_one (F := L) (t := t) uniform
  obtain ⟨x, hx⟩ := ((U.restrict L).restrict F).exists_ord_eq_one
  apply U.ramificationIndex_eq_one_of_ord_algebraMap_eq_one (F := F) (t := x)
  rw [IsScalarTower.algebraMap_apply F L F', U.ord_restrict,
    (U.restrict L).ord_restrict, index, unramified, hx, Nat.cast_one, one_mul, one_mul]

theorem main [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (W : Place K' F') :
    (W.forgetConstants (K := K)).ramificationIndex F = 1 := by
  let U := W.forgetConstants (K := K)
  obtain ⟨t, ht⟩ := U.exists_ord_eq_one
  obtain ⟨c, _, hc, hs, mem⟩ :=
    Place_eq_of_comap_eq_of_forall_mem_nonunits_iff.AlgebraicCurve.ValLoc.exists_mem_adjoin_simple
      (κ := K) hgen t
  let L := F⟮c⟯
  let a : L := ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional
    (show IsIntegral F c from hc.tower_top)
  have : Algebra.IsSeparable F L :=
    isSeparable_adjoin_simple (IsSeparable.tower_top F (show IsSeparable K c from hs))
  have ha : IsIntegral K a := isIntegral_gen_of_isIntegral (F := F) hc
  have sep : (minpoly K a).Separable := by
    rw [← minpoly.algHom_eq (L.val.restrictScalars K) Subtype.val_injective]
    exact hs
  have gen : Algebra.adjoin F ({a} : Set L) = ⊤ := by
    have tower : IntermediateField.adjoin F ({a} : Set L) = ⊤ := adjoin_gen_eq_top (F := F) c
    refine Eq.trans (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (show IsAlgebraic F a from (show IsIntegral F a from ha.tower_top).isAlgebraic)).symm ?_
    exact congrArg IntermediateField.toSubalgebra tower
  have : Algebra.IsIntegral L F' := Algebra.IsIntegral.tower_top (R := F)
  have : IsScalarTower K L F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact fromLayer U L (ramificationIndex_eq_one_finiteLayer ha sep gen (U.restrict L)) ⟨t, mem⟩ ht

end Reduction

end S28CF

end

theorem _root_.AlgebraicCurve.Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (W : AlgebraicCurve.Place K' F') :
    (W.forgetConstants (K := K)).ramificationIndex F = 1 := by
  exact S28CF.main hgen W

/-- A constant-field extension generated by separable algebraic constants has
ramification index one after forgetting constants. -/
theorem
  _root_.AlgebraicCurve.Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (_hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (W : AlgebraicCurve.Place K' F') :
    (W.forgetConstants (K := K)).ramificationIndex F = 1 := by
  exact AlgebraicCurve.Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top hgen W

end Place_ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top
end AlgebraicCurves.Places.Proofs
end ProofImplementation
