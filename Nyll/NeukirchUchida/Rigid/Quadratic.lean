/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Separation
public import Nyll.NeukirchUchida.Rigid.Sign
public import Nyll.NeukirchUchida.Horizontal.ResidueAction

/-!
# Principal units detect split quadratic extensions

If an open subgroup of index two contains the decomposition group, its
nontrivial coset moves a square root of a principal unit of the base.
There is no assumption on the rank or residue characteristic.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Horizontal IsLocalRing
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    [CharZero K] [IsAlgClosure K A] (U : ValuationSubring A)

local notation "V" => U.comap (algebraMap K A)
local notation "R" => integralConjugates K U
local notation "r" => reduceConjugates K U
local notation "P" => RingHom.ker (reduceConjugates K U)

/-- Every quadratic character killing the decomposition group is detected on a
square root of a principal unit. -/
theorem exists_moved_principal (J : OpenSubgroup Gal(A/K))
    (hj : U.decompositionSubgroup K ≤ J.toSubgroup) (hi : J.toSubgroup.index = 2)
    {σ : Gal(A/K)} (hs : σ ∉ J) :
    ∃ x : Kˣ, x ∈ (V).principalUnitGroup ∧ squareCharacter σ x ≠ 0 := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hd : MulAction.stabilizer Gal(A/K) P ≤ U.decompositionSubgroup K := by
    intro g hg
    apply decomposition_of_preserves_reduction
    intro d hn he
    apply hn
    apply (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P)).mp
    rw [MulAction.mem_stabilizer_iff.mp hg]
    exact he
  obtain ⟨y, hy, he, hf⟩ := exists_antiInvariant P J (hd.trans hj) hi hs
  obtain ⟨b, hb⟩ := Algebra.IsInvariant.isInvariant (A := V) (G := Gal(A/K)) (y ^ 2) hf
  have hy' : r y = 1 := by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hy
    exact hy
  have hf' : (y : A) ^ 2 = algebraMap K A (b : K) := congrArg Subtype.val hb.symm
  have hy₀ : (y : A) ≠ 0 := by
    intro h
    have h' : y = 0 := Subtype.ext h
    exact one_ne_zero (hy'.symm.trans (by rw [h', map_zero]))
  have hb₀ : (b : K) ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hy₀ (by rw [hf', h, map_zero])
  refine ⟨Units.mk0 (b : K) hb₀, ((V).valuation_lt_one_iff (b - 1)).mp ?_, ?_⟩
  · rw [Ideal.mem_of_liesOver P (maximalIdeal V), map_sub, hb, map_one,
      RingHom.mem_ker, map_sub, map_pow, hy', one_pow, map_one, sub_self]
  · intro h
    have h' := (squareCharacter_zero_iff σ hf').mp h
    exact units_ne_neg_self (Units.mk0 (y : A) hy₀) (Units.ext
      (h'.symm.trans (congrArg Subtype.val he)))

end Nyll.NeukirchUchida.Rigid
