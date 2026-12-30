/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.TameRestriction
public import Nyll.NeukirchUchida.Horizontal.Constants
public import Nyll.NeukirchUchida.Cyclotomic.Conjugation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The cyclotomic action on horizontal inertia

At a valuation with residue characteristic zero, inertia is abelian and
the decomposition group acts on it through cyclotomic powers. The power
congruence is proved in the Krull topology and works in arbitrary rank.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing
open scoped Topology
open RamificationTheory.HilbertRamification.ValuationSubring renaming residueAction → act

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    (U : ValuationSubring A) [CharZero (ResidueField U)]

/-- Inertia at any valuation in residue characteristic zero is abelian.
The Galois extension may be infinite. -/
theorem inertia_abelian (K : Type*) [Field K] [Algebra K A] [IsGalois K A] :
    IsMulCommutative (U.inertiaSubgroup K) := by
  apply IsMulCommutative.of_comm
  intro g τ
  apply Subtype.ext
  apply Subtype.ext
  change g.val.val * τ.val.val = τ.val.val * g.val.val
  apply mul_inv_eq_iff_eq_mul.mp
  apply AlgEquiv.ext
  intro x
  let E := (FiniteGaloisIntermediateField.adjoin K {x}).toIntermediateField
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
  have he := restricted_inertia_conjugation E g.val τ.val τ.property
    (pow_orderOf_eq_one (τ.val.val.restrictNormal E))
    (a := 1) (fun z _ ↦ by rw [pow_one, show act K U g.val = 1 from g.property]; rfl)
  rw [pow_one] at he
  exact ((g.val.val * τ.val.val * g.val.val⁻¹).restrictNormal_commutes E y).symm.trans
    ((congrArg (algebraMap E A) (DFunLike.congr_fun he y)).trans
      (τ.val.val.restrictNormal_commutes E y))

variable [CharZero K] [IsAlgClosure K A]

private theorem residue_power (g : U.decompositionSubgroup K)
    {m a : ℕ} (hm : 0 < m) (ha : ∀ z : A, z ^ m = 1 → g.val z = z ^ a)
    (n : ℕ) (hn : 0 < n) :
    ∃ b : ℕ, b ≡ a [MOD m] ∧ ∀ z : ResidueField U, z ^ (m * n) = 1 → act K U g z = z ^ b := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  let i : AlgebraicClosure ℚ →+* A := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] A).toRingHom
  let j := constantReduction i U
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (m * n)
  have hz : IsPrimitiveRoot (j ζ) (m * n) := hζ.map_of_injective j.injective
  obtain ⟨b, _, hb⟩ := hz.eq_pow_of_pow_eq_one (show (act K U g (j ζ)) ^ (m * n) = 1 by
    rw [← map_pow, hz.pow_eq_one, map_one])
  have hp (z : ResidueField U) (h : z ^ (m * n) = 1) : act K U g z = z ^ b := by
    obtain ⟨l, _, rfl⟩ := hz.eq_pow_of_pow_eq_one h
    rw [map_pow, ← hb, ← pow_mul, ← pow_mul, Nat.mul_comm b]
  refine ⟨b, ?_, hp⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) m
  have hi : (i ξ) ^ m = 1 := by rw [← map_pow, hξ.pow_eq_one, map_one]
  have hj : IsPrimitiveRoot (j ξ) m := hξ.map_of_injective j.injective
  have he : (j ξ) ^ b = (j ξ) ^ a := by
    rw [← hp (j ξ) (by rw [pow_mul, hj.pow_eq_one, one_pow]), ← map_pow]
    exact congrArg (residue U) (Subtype.ext ((ha _ hi).trans (map_pow i ξ a).symm))
  have hfin : IsOfFinOrder (j ξ) := orderOf_pos_iff.mp (by rw [← hj.eq_orderOf]; exact hm)
  have he' := hfin.pow_eq_pow_iff_modEq.mp he
  rwa [← hj.eq_orderOf] at he'

/-- Every cyclotomic exponent modulo a positive integer describes
conjugation of horizontal inertia by a profinite power in that class. -/
theorem inertia_powerCongruence (g τ : U.decompositionSubgroup K)
    (hτ : τ ∈ U.inertiaSubgroup K) {m a : ℕ} (hm : 0 < m)
    (ha : ∀ z : A, z ^ m = 1 → g.val z = z ^ a) :
    Cyclotomic.PowerCongruence g.val τ.val a m := by
  let γ := g.val * τ.val * g.val⁻¹
  apply mem_closure_iff.mpr
  intro S hS hγ
  let T := (fun t ↦ γ * t) ⁻¹' S
  have ht : T ∈ 𝓝 1 :=
    (hS.preimage (continuous_const.mul continuous_id)).mem_nhds
      (show γ * 1 ∈ S by rw [mul_one]; exact hγ)
  obtain ⟨E, hE, hN, he⟩ := (krullTopology_mem_nhds_one_iff_of_normal K A _).mp ht
  let t := τ.val.restrictNormal E
  obtain ⟨b, hb, hp⟩ := residue_power U g hm ha (orderOf t) (orderOf_pos _)
  have hm' : t ^ (m * orderOf t) = 1 := by
    rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hr := restricted_inertia_conjugation E g τ hτ hm' hp
  have hmem : γ⁻¹ * τ.val ^ b ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
    exact inv_mul_eq_one.mpr hr
  have hu : γ * (γ⁻¹ * τ.val ^ b) ∈ S := he hmem
  rw [mul_inv_cancel_left] at hu
  exact ⟨_, hu, b, hb, rfl⟩

end Nyll.NeukirchUchida.Horizontal
