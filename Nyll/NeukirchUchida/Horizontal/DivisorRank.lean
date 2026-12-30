/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RankChange
public import Nyll.NeukirchUchida.Horizontal.Support
public import Nyll.NeukirchUchida.Horizontal.ResidueBound
public import Nyll.NeukirchUchida.Horizontal.MaximalRank
public import Nyll.NeukirchUchida.Horizontal.RelativeStep
public import Nyll.NeukirchUchida.Rigid.GaussDegree
public import Nyll.NeukirchUchida.Rigid.GaussBase
public import Nyll.NeukirchUchida.Rigid.RankOne

/-! # Rank and residue bounds for horizontal divisors -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField IsLocalRing ValuationSubring WithZero AlgebraicCurve Rigid

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {U : ValuationSubring A} {W : ValuationSubring B}
    {d : ℕ}

/-- Discrete valuations have no proper nontrivial coarsening. -/
theorem discrete_coatom {v : Valuation K ℤᵐ⁰} (hv : Function.Surjective v) :
    IsCoatom v.valuationSubring := by
  constructor
  · obtain ⟨a, ha⟩ := hv (exp 1)
    intro he
    have h : a ∈ v.valuationSubring := he.symm ▸ mem_top a
    have hle := (v.mem_valuationSubring_iff _).mp h
    rw [ha, ← exp_zero, exp_le_exp] at hle
    omega
  intro V hV
  obtain ⟨a, ha, hn⟩ := Set.not_subset.mp hV.not_ge
  have ht : 1 < v a := lt_of_not_ge (mt (v.mem_valuationSubring_iff _).mp hn)
  have ha₀ := v.ne_zero_iff.mp (zero_lt_one.trans ht).ne'
  apply top_unique
  intro b _
  by_cases hb : b = 0
  · exact hb.symm ▸ V.zero_mem
  have ha' : 1 < Units.mk0 (v a) (v.ne_zero_iff.mpr ha₀) := ht
  obtain ⟨n, h⟩ := exists_lt_pow ha' (Units.mk0 (v b) (v.ne_zero_iff.mpr hb))
  have h' : v b ≤ v a ^ n := h.le
  have hu : b / a ^ n ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_one.trans ht) _)]
    exact h'
  simpa only [div_mul_cancel₀ _ (pow_ne_zero n ha₀)] using V.mul_mem _ _ (hV.le hu) (pow_mem ha n)

/-- Prolonging a rank-one valuation through an algebraic extension
preserves rank one. -/
theorem coatom_of_restriction [Algebra.IsAlgebraic K A]
    (h : IsCoatom (U.comap (algebraMap K A))) : IsCoatom U := by
  refine ⟨fun e ↦ h.1 (top_unique fun x _ ↦ ?_), fun V hv ↦ ?_⟩
  · rw [ValuationSubring.mem_comap, e]
    exact mem_top _
  apply eq_top_of_comap_eq_top (K := K)
  exact h.2 _ (lt_of_le_of_ne (fun _ hx ↦ hv.le hx)
    fun he ↦ hv.ne (eq_of_le_of_comap_eq hv.le he))

private theorem rank_le_one {v : Valuation K ℤᵐ⁰} (x : Fin d → Kˣ)
    (h : ValueIndependent v.valuationSubring x) : d ≤ 1 := by
  let f := (LinearMap.proj (⟨v, Set.mem_singleton v⟩ : ({v} : Set (Valuation K ℤᵐ⁰)))).comp
    (orders {v})
  have hi : LinearIndependent ℤ (fun i ↦ f (Additive.ofMul (x i))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro e he
    apply h
    let a := ∏ i, x i ^ e i
    have hv : orders {v} (Additive.ofMul a) = 0 := by
      ext ⟨w, hw⟩
      obtain rfl := Set.mem_singleton_iff.mp hw
      change f (Additive.ofMul a) = 0
      simp only [a, ofMul_prod, ofMul_zpow, map_sum, map_smul]
      exact he
    exact (Valuation.mem_unitGroup_iff _ _ _).mpr (orders_eq_zero.mp hv v rfl)
  simpa only [Fintype.card_fin, Module.finrank_self] using hi.fintype_card_le_finrank

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- The rank test on the original fields follows from the dyadic test at
the top subgroup. -/
theorem SendsDyadic.values [CharZero (ResidueField U)] (h : SendsDyadic φ U W)
    {x : Fin d → Kˣ} (hx : SquareIndependent (U.comap (algebraMap K A)) x) :
    ∃ y : Fin d → Lˣ, ValueIndependent (W.comap (algebraMap L B)) y := by
  let H : OpenSubgroup Gal(A/K) := ⊤
  let F := fixedField H.toSubgroup
  let D := imageFixedField φ H
  have hf : Function.Surjective (algebraMap K F) := by
    intro z
    have hz : (z : A) ∈ (⊥ : IntermediateField K A) := by
      rw [← InfiniteGalois.fixedField_bot]
      exact z.property
    obtain ⟨a, ha⟩ := mem_bot.mp hz
    exact ⟨a, Subtype.ext ha⟩
  have hh : SquareIndependent ((U.comap (algebraMap F A)).comap (algebraMap K F)) x := by
    rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨a, ha⟩ := hh.map_of_surjective _ hf
  obtain ⟨b, hb⟩ := h.independent H ha
  have hi := independent_mod_of_square_test (mem_radicalKernel_of_pow H h) hb
  have hv : ValueIndependent (W.comap (algebraMap D B)) b :=
    fun e he ↦ hi e (h.fixedRadicals H he)
  have he := hv.descend L
  rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at he

/-- A nontrivial coarsening of a full-rank valuation has rank one if
its independent values can be transported back to a discrete place. -/
theorem ValueBasis.rank_one
    [CharZero (ResidueField W)] (b : ValueBasis (W.comap (algebraMap L B)) d)
    (hn : W ≠ ⊤) (h : SendsDyadic φ.symm W U)
    {v : Valuation K ℤᵐ⁰} (hu : U.comap (algebraMap K A) = v.valuationSubring) : d = 1 := by
  obtain ⟨x, hx⟩ := b.independent
  obtain ⟨y, hy⟩ := h.values hx
  rw [hu] at hy
  exact (rank_le_one y hy).antisymm (b.positive (mt (eq_top_of_comap_eq_top W) hn))

end Nyll.NeukirchUchida.Horizontal
