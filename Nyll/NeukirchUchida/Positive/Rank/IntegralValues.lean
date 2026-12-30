/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.BoundedValues
public import Nyll.NeukirchUchida.Horizontal.ValueRank

/-! # Integral bases for full-rank valuations over finite fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal Module

variable {K : Type*} [Field K] {V : ValuationSubring K} {d : ℕ} {x : Fin d → Kˣ}

/-- A single integral basis of values witnesses independence modulo
all positive exponents. -/
theorem basis_values (b : ValueBasis V d) :
    ∃ y : Fin d → Kˣ, ∀ n : ℕ, IndependentValuesMod V n y := by
  choose u hu using fun i : Fin d ↦ b.surjective (Pi.single i 1)
  refine ⟨fun i ↦ (u i).toMul, ?_⟩
  intro n e a he i
  have hv := (b.zero_iff _).mpr he
  simp only [ofMul_mul, ofMul_prod, ofMul_zpow, ofMul_toMul, ofMul_pow, map_add, map_sum,
    map_smul, hu, map_nsmul] at hv
  have hi := congrFun hv i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hi
  simp only [zsmul_eq_mul, nsmul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
  exact ⟨-b.value (Additive.ofMul a) i, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hi⟩

/-- A family of independent values has length bounded by the number
of integral coordinates of the value group. -/
theorem basis_dimension (h : ValueIndependent V x)
    {r : ℕ} (b : ValueBasis V r) : d ≤ r := by
  have hi : LinearIndependent ℤ (fun i ↦ b.value (Additive.ofMul (x i))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro e he
    apply h
    rw [← b.zero_iff]
    simp only [ofMul_prod, ofMul_zpow, map_sum, map_smul]
    exact he
  simpa only [Fintype.card_fin, Module.finrank_pi] using hi.fintype_card_le_finrank

/-- Bounded denominators of a fixed finite generating family of
values suffice to produce an integral basis. -/
theorem basis_of_bounded {N : ℕ} (hn : 0 < N)
    (hx : ∀ a : Kˣ, ∃ e : Fin d → ℤ, a ^ N / (∏ i, x i ^ e i) ∈ V.unitGroup) :
    ∃ r, Nonempty (ValueBasis V r) := by
  let v : Additive Kˣ →ₗ[ℤ] Additive V.ValueGroupˣ :=
    (Units.map V.valuation.toMonoidWithZeroHom.toMonoidHom).toAdditive.toIntLinearMap
  have hv (a : Kˣ) : v (Additive.ofMul a) = 0 ↔ a ∈ V.unitGroup := by
    change Units.map V.valuation.toMonoidWithZeroHom.toMonoidHom a = 1 ↔ _
    rw [Units.ext_iff, V.mem_unitGroup_iff]
    rfl
  let f := N • v
  have hf (a : Kˣ) : f (Additive.ofMul a) = v (Additive.ofMul (a ^ N)) := by
    rw [ofMul_pow, map_nsmul]
    rfl
  have hfg : f.range.FG := by
    refine (Submodule.fg_span (R := ℤ) (Set.finite_range
      (fun i ↦ v (Additive.ofMul (x i))))).of_le ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨e, he⟩ := hx a.toMul
    have hu := (hv _).mpr he
    rw [ofMul_div, map_sub, sub_eq_zero] at hu
    rw [show a = Additive.ofMul a.toMul from rfl, hf, hu, ofMul_prod, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [ofMul_zpow, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have : Module.Finite ℤ f.range := Module.Finite.iff_fg.mpr hfg
  let e := (finBasis ℤ f.range).equivFun
  refine ⟨_, ⟨⟨e.toLinearMap.comp f.rangeRestrict,
    e.surjective.comp f.surjective_rangeRestrict, fun a ↦ ?_⟩⟩⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_eq_zero_iff _ e.injective,
    Subtype.ext_iff]
  change f (Additive.ofMul a) = 0 ↔ _
  rw [hf, hv, V.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow,
    pow_eq_one_iff_of_nonneg zero_le hn.ne', V.mem_unitGroup_iff]

/-- Full rational rank implies a free value group of precisely the
same integral rank, in all positive characteristics. -/
theorem full_value_basis (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.EssFiniteType k K] (h : ValueIndependent V x)
    (hd : Algebra.trdeg k K ≤ d) : Nonempty (ValueBasis V d) := by
  obtain ⟨N, hn, hx⟩ := bounded_values k h hd
  obtain ⟨r, ⟨b⟩⟩ := basis_of_bounded hn hx
  obtain ⟨y, hy⟩ := basis_values b
  have hr : r ≤ d := Nat.cast_le.mp (((hy 2).le_trdeg k (by decide)).trans hd)
  have he := le_antisymm hr (basis_dimension h b)
  exact he ▸ ⟨b⟩

end Nyll.NeukirchUchida.Positive
