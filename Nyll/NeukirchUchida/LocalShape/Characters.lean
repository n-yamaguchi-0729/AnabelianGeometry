/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.LocalPower
public import Nyll.NeukirchUchida.LocalShape.RankThree
public import Nyll.NeukirchUchida.Cyclotomic.Transfer

/-!
# Kummer characters detected modulo ideal powers

The radicals lie in an absolute closure. An action through a product of
characters corresponds to a radical of the product. If the latter is not a
p-th power at some finite residue level, the character cannot vanish.
-/

@[expose] public section

open Ideal MulAction NumberField IntermediateField
open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

variable {A : Type*} [Field A] [CharZero A] {U : OpenSubgroup Gal(A/ℚ)}
    {J : Subgroup Gal(A/ℚ)} {p : ℕ}

/-- The subgroup acts on a p-th root of the given integer through the indicated factors. -/
def ActsOnRoot (x : 𝓞 (fixedField U.toSubgroup)) (f : J → rootsOfUnity p A) : Prop :=
  ∃ u : A, u ^ p = (x : A) ∧ ∀ g : J, g.val u = (f g).val.val * u

variable {x y : 𝓞 (fixedField U.toSubgroup)} {f g : J → rootsOfUnity p A}

theorem ActsOnRoot.mul (hx : ActsOnRoot x f) (hy : ActsOnRoot y g) :
    ActsOnRoot (x * y) (fun σ ↦ f σ * g σ) := by
  obtain ⟨u, hu, hfu⟩ := hx
  obtain ⟨v, hv, hgv⟩ := hy
  refine ⟨u * v, ?_, fun σ ↦ ?_⟩
  · rw [mul_pow, hu, hv]
    rfl
  · rw [map_mul, hfu, hgv]
    exact mul_mul_mul_comm ..

theorem ActsOnRoot.pow (hx : ActsOnRoot x f) (i : ℕ) :
    ActsOnRoot (x ^ i) (fun σ ↦ f σ ^ i) := by
  obtain ⟨u, hu, hfu⟩ := hx
  refine ⟨u ^ i, ?_, fun σ ↦ ?_⟩
  · rw [pow_right_comm, hu]
    rfl
  · rw [map_pow, hfu, mul_pow]
    rfl

variable [IsAlgClosure ℚ A]

/-- A local integral Kummer character on a subgroup fixing the coefficient group. -/
theorem exists_action_on_root [TopologicalSpace (rootsOfUnity p A)]
    [DiscreteTopology (rootsOfUnity p A)] (hp : 0 < p)
    (hJU : J ≤ U.toSubgroup) (hJ : ∀ σ ∈ J, Cyclotomic.Fixes σ p) (hx : x ≠ 0) :
    ∃ f : J →ₜ* rootsOfUnity p A, ActsOnRoot x f := by
  have : NeZero p := ⟨hp.ne'⟩
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x : A) hp
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at hu
    exact hx (RingOfIntegers.ext (Subtype.ext hu.symm))
  let r (g : J) : rootsOfUnity p A := rootsOfUnity.mkOfPowEq (g.val u / u) (by
    have h := (mem_fixedField_iff _ _).mp (x : fixedField U.toSubgroup).property g.val
      (hJU g.property)
    rw [div_pow, ← map_pow, hu, h]
    exact div_self (hu ▸ pow_ne_zero p hu₀))
  have he (g : J) : g.val u = (r g).val.val * u := (div_mul_cancel₀ _ hu₀).symm
  let χ : J →* rootsOfUnity p A :=
    { toFun := r
      map_one' := rootsOfUnity.coe_injective (div_self hu₀)
      map_mul' := fun a b ↦ by
        apply rootsOfUnity.coe_injective
        apply mul_right_cancel₀ hu₀
        rw [← he]
        change a.val (b.val u) = (r a).val.val * (r b).val.val * u
        rw [he b, map_mul, hJ _ a.property _ ((mem_rootsOfUnity' _ _).mp (r b).property),
          he a, mul_comm (r a).val.val (r b).val.val, mul_assoc] }
  have hc : Continuous χ := by
    apply continuous_of_tendsto_nhds_one
    rw [nhds_discrete (rootsOfUnity p A), Filter.tendsto_pure]
    have ho := (stabilizer_isOpen_of_isIntegral (K := ℚ) u).preimage
      (continuous_subtypeVal (p := (· ∈ J)))
    filter_upwards [ho.mem_nhds (show (1 : J).val ∈ stabilizer Gal(A/ℚ) u from
      Subgroup.one_mem _)] with g hg
    apply rootsOfUnity.coe_injective
    exact (div_eq_one_iff_eq hu₀).mpr (show g.val u = u from hg)
  exact ⟨⟨χ, hc⟩, u, hu, he⟩

/-- A failed local power test detects a nontrivial character. -/
theorem ActsOnRoot.detect [NumberField (fixedField U.toSubgroup)] (h : ActsOnRoot x f)
    {P : Ideal (𝓞 A)} [P.IsPrime] (hp : P.under ℤ ≠ ⊥) (hp' : 0 < p)
    (hle : U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P ≤ J) {n : ℕ}
    (hn : ∀ a : 𝓞 (fixedField U.toSubgroup),
      x - a ^ p ∉ (P.under (𝓞 (fixedField U.toSubgroup))) ^ n) : ∃ g, f g ≠ 1 := by
  obtain ⟨u, hu, hfu⟩ := h
  by_contra! he
  obtain ⟨a, ha⟩ := local_power_of_fixed (U := U) hp hp' x hu (fun σ hs ht ↦ by
    have he' := hfu ⟨σ, hle ⟨hs, ht⟩⟩
    rw [he] at he'
    exact he'.trans (one_mul _)) n
  exact hn a ha

end Nyll.NeukirchUchida.LocalShape
