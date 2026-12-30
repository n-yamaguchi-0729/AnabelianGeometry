/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Nyll.EtaleFundamentalGroups.Completions.FiniteEtale.ClosedPrime
public import Nyll.SchemeTheory.RingTheory.Ramification.BaseChange.Flat

/-!
# Chosen primes after completion base change

A faithfully flat local base change which maps the old maximal ideal onto
the new maximal ideal carries the maximal ideal of every local algebra to a
maximal ideal of the tensor product.  For maximal-adic completion the two
required closed-fibre facts are provided by the completion API.  Combining
this prime producer with flat-base-change invariance transports the original
ramification index to the completed chosen tensor factor.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open scoped TensorProduct

universe uR uR' uS

/-- Ramification index is unchanged after a closed-point-preserving
faithfully flat base change, for the canonical maximal ideal in the tensor
product. -/
theorem tensorProduct_map_maximalIdeal_ramificationIdx_eq
    {R : Type uR} {R' : Type uR'} {S : Type uS}
    [CommRing R] [CommRing R'] [CommRing S]
    [IsLocalRing R] [IsLocalRing R'] [IsLocalRing S]
    [Algebra R R'] [Algebra R S]
    [IsLocalHom (algebraMap R R')] [IsLocalHom (algebraMap R S)]
    [Module.FaithfullyFlat R R'] [Module.Flat R S]
    (hmax : (IsLocalRing.maximalIdeal R).map (algebraMap R R') =
      IsLocalRing.maximalIdeal R')
    (hres : Function.Bijective
      (IsLocalRing.ResidueField.map (algebraMap R R'))) :
    let T := R' ⊗[R] S
    let : Algebra S T := Algebra.TensorProduct.rightAlgebra
    ((IsLocalRing.maximalIdeal S).map (algebraMap S T)).ramificationIdx R' =
      (IsLocalRing.maximalIdeal S).ramificationIdx R := by
  intro T sharedOwner2
  let : IsScalarTower R S T :=
    Algebra.TensorProduct.right_isScalarTower
  let : Algebra R' T := Algebra.TensorProduct.leftAlgebra
  let : IsScalarTower R R' T := inferInstance
  let : Module.FaithfullyFlat S T :=
    Module.FaithfullyFlat.of_linearEquiv
      (R := S) (M := S ⊗[R] R')
      (Algebra.TensorProduct.commRight R S R').symm.toLinearEquiv
  let p := IsLocalRing.maximalIdeal R
  let q := IsLocalRing.maximalIdeal S
  let p' := IsLocalRing.maximalIdeal R'
  let q' := q.map (algebraMap S T)
  have : q.IsMaximal := IsLocalRing.maximalIdeal.isMaximal S
  let : q.LiesOver p :=
    Ideal.LiesOver.mk (IsLocalRing.maximalIdeal_comap (algebraMap R S)).symm
  have hgeom :=
    tensorProduct_map_liesOver_maximalIdeal_of_residueFieldMap_bijective
      (R := R) (R' := R') q hmax hres
  let : q'.IsPrime := hgeom.1.isPrime
  let : q'.LiesOver p' := hgeom.2
  exact ramificationIdx_eq_of_flat_baseChange_mapped_primes
    p q p' q' hmax rfl

/-- After maximal-adic completion of a Noetherian local base DVR, the
canonical maximal ideal in the tensor product has the same ramification
index as the original maximal ideal.

This is the form used after localizing a branch at its height-one generic
point.  The completion map supplies flatness, locality, equality of maximal
ideals, and the residue-field isomorphism. -/
theorem adicCompletion_tensorProduct_maximalIdeal_ramificationIdx_eq
    {R : Type uR} {S : Type uS}
    [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsNoetherianRing R] [IsLocalRing S]
    [IsDiscreteValuationRing R]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [FaithfulSMul R S] :
    let R' := AdicCompletion (IsLocalRing.maximalIdeal R) R
    let T := R' ⊗[R] S
    letI : Algebra S T := Algebra.TensorProduct.rightAlgebra
    ((IsLocalRing.maximalIdeal S).map (algebraMap S T)).ramificationIdx R' =
      (IsLocalRing.maximalIdeal S).ramificationIdx R := by
  intro R'
  let : Module.FaithfullyFlat R R' :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Module.Flat R S := inferInstance
  exact tensorProduct_map_maximalIdeal_ramificationIdx_eq
    (R' := R') AdicCompletion.maximalIdeal_eq_map.symm
    (AdicCompletion.residueField_map_bijective R)

end EtaleFundamentalGroups

end
