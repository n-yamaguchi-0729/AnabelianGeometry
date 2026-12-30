/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RankBound
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Value classes modulo powers over a finite field -/

public section

namespace Nyll.NeukirchUchida.Positive

open Module

variable {L : Type*} [Field L] (V : ValuationSubring L) (ℓ : ℕ)

private def divisibleValues : Subgroup Lˣ :=
  Subgroup.ofDiv {x | ∃ a : Lˣ, x * a ^ ℓ ∈ V.unitGroup}
    ⟨1, 1, by rw [one_pow, one_mul]; exact V.unitGroup.one_mem⟩
    (by
      rintro x ⟨a, ha⟩ y ⟨b, hb⟩
      refine ⟨a / b, ?_⟩
      rw [← div_eq_mul_inv x, div_pow, div_mul_div_comm]
      exact V.unitGroup.div_mem ha hb)

variable (k : Type*) [Field k] [Finite k] [Algebra k L] [FinTrdeg k L] [Fact ℓ.Prime]

private theorem finite_if_bounded {q : ℕ} [Fact q.Prime] (G : Type*)
    [AddCommGroup G] [Module (ZMod q) G] (m : ℕ)
    (h : ∀ v : Fin (m + 1) → G, ¬ LinearIndependent (ZMod q) v) :
    Finite G := by
  have hfin : Module.Finite (ZMod q) G := by
    apply (Module.rank_lt_aleph0_iff (R := ZMod q) (M := G)).mp
    by_contra! hn
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := m + 1)
      (Cardinal.natCast_lt_aleph0.le.trans hn)
    exact h v hv
  exact Module.finite_of_finite (ZMod q) (M := G)

include k in
private theorem finite_values : Finite (Lˣ ⧸ divisibleValues V ℓ) := by
  let S := divisibleValues V ℓ
  let Q := Additive (Lˣ ⧸ S)
  let q (x : Lˣ) : Q := Additive.ofMul (QuotientGroup.mk' S x)
  have hq : Function.Surjective q := Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective S)
  have hz (x : Lˣ) : q x = 0 ↔ ∃ a : Lˣ, x * a ^ ℓ ∈ V.unitGroup :=
    QuotientGroup.eq_one_iff (N := S) x
  let : Module (ZMod ℓ) Q := AddCommGroup.zmodModule (G := Q) (n := ℓ) fun a ↦ by
    obtain ⟨x, rfl⟩ := hq a
    have h : q (x ^ ℓ) = 0 := (hz _).mpr
      ⟨x⁻¹, by rw [inv_pow, mul_inv_cancel]; exact V.unitGroup.one_mem⟩
    simpa only [q, map_pow, ofMul_pow] using h
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k L)
  refine finite_if_bounded (q := ℓ) Q d ?_
  intro v hv
  choose x hx using fun i ↦ hq (v i)
  have hi : IndependentValuesMod V ℓ x := by
    intro e a ha i
    have he : q (∏ j, x j ^ e j) = 0 := (hz _).mpr ⟨a, ha⟩
    have ht : ∑ j, (e j : ZMod ℓ) • v j = 0 := by
      have hsum : ∑ j, e j • q (x j) = 0 := by
        simpa only [q, map_prod, ofMul_prod, map_zpow, ofMul_zpow] using he
      refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) hsum
      rw [← hx]
      exact Int.cast_smul_eq_zsmul (ZMod ℓ) (e j) (q (x j))
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Fintype.linearIndependent_iff.mp hv _ ht i)
  have h := hi.le_trdeg k (Fact.out (p := ℓ.Prime)).one_lt
  rw [hd, Nat.cast_le] at h
  omega

include k in
/-- Even after an infinite algebraic extension of constants one can
pass to an infinite subsequence whose ratios have value divisible by
the chosen prime. The limiting valuation need not be discrete. -/
theorem divisible_subsequence (y : ℕ → Lˣ) :
    ∃ f : ℕ ↪ ℕ, ∀ n, ∃ a : Lˣ, y (f n) / y (f 0) * a ^ ℓ ∈ V.unitGroup := by
  classical
  have := finite_values V ℓ k
  let g := (QuotientGroup.mk' (divisibleValues V ℓ)) ∘ y
  obtain ⟨a, h⟩ := Finite.exists_infinite_fiber g
  let e := Infinite.natEmbedding (g ⁻¹' {a})
  refine ⟨e.trans (Function.Embedding.subtype _), fun n ↦ ?_⟩
  exact (QuotientGroup.eq_iff_div_mem (N := divisibleValues V ℓ)).mp
    ((show g (e n) = a from (e n).property).trans (show g (e 0) = a from (e 0).property).symm)

end Nyll.NeukirchUchida.Positive
