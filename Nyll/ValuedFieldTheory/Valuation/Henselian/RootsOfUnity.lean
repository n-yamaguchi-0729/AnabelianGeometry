/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Nyll.ValuedFieldTheory.Valuation.PrincipalUnitTorsion
import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-!
# Roots of unity in valuation rings

Reduction on roots of unity of order invertible in the residue field is
injective and, for a Henselian valuation ring, surjective. Roots of nonzero
order in the field also belong to the valuation ring.
-/

@[expose] public section

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- Reduction is injective on roots with order invertible in the residue field. -/
theorem rootsOfUnityReduction_injective
    (n : ℕ) [NeZero (n : IsLocalRing.ResidueField A)] :
    Function.Injective (restrictRootsOfUnity (IsLocalRing.residue A) n) := by
  intro x y hxy
  have hres : IsLocalRing.residue A ((x : Aˣ) : A) =
      IsLocalRing.residue A ((y : Aˣ) : A) :=
    congrArg (fun z : rootsOfUnity n (IsLocalRing.ResidueField A) =>
      ((z : (IsLocalRing.ResidueField A)ˣ) : IsLocalRing.ResidueField A)) hxy
  apply rootsOfUnity.coe_injective
  exact IsLocalRing.eq_of_pow_eq_one_of_residue_eq_of_natCast_ne_zero
    (NeZero.ne (n : IsLocalRing.ResidueField A))
    ((mem_rootsOfUnity' n (x : Aˣ)).mp x.property)
    ((mem_rootsOfUnity' n (y : Aˣ)).mp y.property) hres

/-- Hensel's lemma lifts every prime-to-residue-characteristic root of unity. -/
theorem rootsOfUnityReduction_surjective
    [HenselianRing A (IsLocalRing.maximalIdeal A)]
    (n : ℕ) [NeZero (n : IsLocalRing.ResidueField A)] :
    Function.Surjective (restrictRootsOfUnity (IsLocalRing.residue A) n) := by
  have : NeZero n := .of_neZero_natCast (IsLocalRing.ResidueField A)
  intro y
  obtain ⟨a, hapow, ha⟩ := HenselianRing.exists_pow_eq_one_residue_eq_of_natCast_ne_zero
    (NeZero.ne (n : IsLocalRing.ResidueField A))
    ((mem_rootsOfUnity' n (y : (IsLocalRing.ResidueField A)ˣ)).mp y.property)
  exact ⟨rootsOfUnity.mkOfPowEq a hapow, rootsOfUnity.coe_injective ha⟩

/-- All field roots of nonzero order belong to a valuation ring. -/
theorem rootsOfUnity_toField_bijective (n : ℕ) [NeZero n] :
    Function.Bijective (restrictRootsOfUnity (algebraMap A K) n) := by
  constructor
  · intro x y hxy
    apply rootsOfUnity.coe_injective
    apply Subtype.ext
    exact congrArg (fun z : rootsOfUnity n K => ((z : Kˣ) : K)) hxy
  · intro ζ
    have hpow : ((ζ : Kˣ) : K) ^ n = 1 :=
      (mem_rootsOfUnity' n (ζ : Kˣ)).mp ζ.property
    let a : A := ⟨(ζ : Kˣ), A.mem_of_nat_pow_eq_one (NeZero.ne n) hpow⟩
    have hapow : a ^ n = 1 := Subtype.ext hpow
    refine ⟨rootsOfUnity.mkOfPowEq a hapow, ?_⟩
    apply rootsOfUnity.coe_injective
    rfl

end ValuationSubring

open IsLocalRing in
/-- Reduction is bijective on the roots of unity of order dividing `m` when the
residue characteristic does not divide `m`. -/
theorem ValuationSubring.residue_injOn_pow_eq_one_and_exists_residue_eq_of_isAlgClosed
    (K : Type*) [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (m : ℕ) (hm : (m : ResidueField ↥A) ≠ 0) :
    (∀ ζ₁ ζ₂ : ↥A, ζ₁ ^ m = 1 → ζ₂ ^ m = 1 → residue ↥A ζ₁ = residue ↥A ζ₂ → ζ₁ = ζ₂) ∧
    (∀ u : ResidueField ↥A, u ^ m = 1 → ∃ ζ : ↥A, ζ ^ m = 1 ∧ residue ↥A ζ = u) := by
  let : StrictlyHenselianLocalRing ↥A := strictlyHenselianLocalRing_of_isIntegrallyClosed ↥A K
  exact ⟨fun _ _ h₁ h₂ h => eq_of_pow_eq_one_of_residue_eq_of_natCast_ne_zero hm h₁ h₂ h,
    fun _ hu => HenselianRing.exists_pow_eq_one_residue_eq_of_natCast_ne_zero hm hu⟩
