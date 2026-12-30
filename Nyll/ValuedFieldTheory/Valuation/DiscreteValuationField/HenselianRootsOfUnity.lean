/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.HenselLemma
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic

import Nyll.ValuedFieldTheory.Valuation.PrincipalUnitTorsion

/-!
# Reduction of roots of unity over a Henselian DVF

If the root order is nonzero in the residue field, Hensel lifting and
uniqueness make reduction bijective on roots of unity. No completeness or
finiteness assumption on the residue field is needed.
-/

@[expose] public section

namespace ValuationTheory.DiscreteValuationField.HenselianDVF

universe u v

variable {K : Type u} [Field K] (F : HenselianDVF.{u, v} K)

/-- Reduction on the actual group of roots of unity in the valuation ring. -/
noncomputable def rootsOfUnityReduction (n : ℕ) :
    rootsOfUnity n F.valuationSubring →* rootsOfUnity n F.residueField :=
  restrictRootsOfUnity F.residueMap n

@[simp] theorem rootsOfUnityReduction_apply (n : ℕ)
    (ζ : rootsOfUnity n F.valuationSubring) :
    ((rootsOfUnityReduction F n ζ : F.residueFieldˣ) : F.residueField) =
      F.residueMap ((ζ : F.valuationSubringˣ) : F.valuationSubring) := rfl

/-- Reduction is injective when the root order is nonzero in the residue field. -/
theorem rootsOfUnityReduction_injective (n : ℕ) [NeZero (n : F.residueField)] :
    Function.Injective (rootsOfUnityReduction F n) := by
  intro x y hxy
  have hres : F.residueMap ((x : F.valuationSubringˣ) : F.valuationSubring) =
      F.residueMap ((y : F.valuationSubringˣ) : F.valuationSubring) :=
    congrArg (fun z : rootsOfUnity n F.residueField =>
      ((z : F.residueFieldˣ) : F.residueField)) hxy
  exact rootsOfUnity.coe_injective
    (IsLocalRing.eq_of_pow_eq_one_of_residue_eq_of_natCast_ne_zero (NeZero.ne (n : F.residueField))
      ((mem_rootsOfUnity' n (x : F.valuationSubringˣ)).mp x.property)
      ((mem_rootsOfUnity' n (y : F.valuationSubringˣ)).mp y.property) hres)

/-- Each residual root of unity lifts to an actual root in the valuation ring. -/
theorem rootsOfUnityReduction_surjective (n : ℕ) [NeZero (n : F.residueField)] :
    Function.Surjective (rootsOfUnityReduction F n) := by
  let : NeZero n := .of_neZero_natCast F.residueField
  let : HenselianRing F.valuationSubring F.maximalIdeal := F.instHenselian
  intro y
  obtain ⟨a, hapow, hares⟩ := HenselianRing.exists_pow_eq_one_residue_eq_of_natCast_ne_zero
    (NeZero.ne (n : F.residueField)) ((mem_rootsOfUnity' n (y : F.residueFieldˣ)).mp y.property)
  exact ⟨rootsOfUnity.mkOfPowEq a hapow, rootsOfUnity.coe_injective hares⟩

/-- Reduction is a bijection on roots whose order is invertible in the residue field. -/
theorem rootsOfUnityReduction_bijective (n : ℕ) [NeZero (n : F.residueField)] :
    Function.Bijective (rootsOfUnityReduction F n) :=
  ⟨rootsOfUnityReduction_injective F n, rootsOfUnityReduction_surjective F n⟩

/-- The multiplicative equivalence obtained from actual root reduction. -/
noncomputable def rootsOfUnityReductionEquiv (n : ℕ) [NeZero (n : F.residueField)] :
    rootsOfUnity n F.valuationSubring ≃* rootsOfUnity n F.residueField :=
  MulEquiv.ofBijective (rootsOfUnityReduction F n) (rootsOfUnityReduction_bijective F n)

@[simp] theorem rootsOfUnityReductionEquiv_apply (n : ℕ) [NeZero (n : F.residueField)]
    (ζ : rootsOfUnity n F.valuationSubring) :
    rootsOfUnityReductionEquiv F n ζ = rootsOfUnityReduction F n ζ := rfl

/-- Inclusion of the valuation ring induces a bijection on roots of nonzero order. -/
theorem rootsOfUnity_toField_bijective (D : DVF.{u, v} K)
    (n : ℕ) [NeZero n] :
    Function.Bijective (restrictRootsOfUnity (algebraMap D.valuationSubring K) n) := by
  constructor
  · intro x y hxy
    apply rootsOfUnity.coe_injective
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity n K => ((z : Kˣ) : K)) hxy
  · intro ζ
    have hpow : ((ζ : Kˣ) : K) ^ n = 1 :=
      (mem_rootsOfUnity' n (ζ : Kˣ)).mp ζ.property
    let a : D.valuationSubring := ⟨((ζ : Kˣ) : K),
      D.valuation.valuationSubring.mem_of_nat_pow_eq_one (NeZero.ne n) hpow⟩
    have hapow : a ^ n = 1 := by
      apply Subtype.ext
      exact hpow
    refine ⟨rootsOfUnity.mkOfPowEq a hapow, ?_⟩
    apply rootsOfUnity.coe_injective
    rfl

/-- Roots of nonzero order in the valuation ring identified with those in the field. -/
noncomputable def rootsOfUnityFieldEquiv (D : DVF.{u, v} K)
    (n : ℕ) [NeZero n] : rootsOfUnity n D.valuationSubring ≃* rootsOfUnity n K :=
  MulEquiv.ofBijective (restrictRootsOfUnity (algebraMap D.valuationSubring K) n)
    (rootsOfUnity_toField_bijective D n)

/-- Reduction identifies the actual field roots with the residue-field roots.
Every field root is first regarded as a valuation-ring unit. -/
noncomputable def fieldRootsOfUnityReductionEquiv
    (n : ℕ) [NeZero (n : F.residueField)] :
    rootsOfUnity n K ≃* rootsOfUnity n F.residueField :=
  let : NeZero n := .of_neZero_natCast F.residueField
  (rootsOfUnityFieldEquiv F.toDVF n).symm.trans (rootsOfUnityReductionEquiv F n)

/-- The field-root equivalence is the actual residue map on integral roots. -/
@[simp] theorem fieldRootsOfUnityReductionEquiv_toField
    (n : ℕ) [NeZero (n : F.residueField)] (ζ : rootsOfUnity n F.valuationSubring) :
    fieldRootsOfUnityReductionEquiv F n
        (restrictRootsOfUnity (algebraMap F.valuationSubring K) n ζ) =
      rootsOfUnityReduction F n ζ := by
  have : NeZero n := .of_neZero_natCast F.residueField
  change rootsOfUnityReductionEquiv F n
    ((rootsOfUnityFieldEquiv F.toDVF n).symm ((rootsOfUnityFieldEquiv F.toDVF n) ζ)) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

end ValuationTheory.DiscreteValuationField.HenselianDVF
