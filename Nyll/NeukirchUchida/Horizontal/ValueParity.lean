/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.EvenAt
public import Nyll.NeukirchUchida.Horizontal.IndependentValues
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Finiteness of value classes modulo squares -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Module

variable {L : Type*} [Field L] (V : ValuationSubring L)

private def evenSubgroup : Subgroup Lˣ :=
  Subgroup.ofDiv {x | EvenAt V x}
    ⟨1, 1, by rw [one_pow, one_mul]; exact V.unitGroup.one_mem⟩
    (fun _ hx _ hy ↦ by rw [← div_eq_mul_inv]; exact EvenAt.div hx hy)

variable [CharZero L] [FinTrdeg ℚ L] [CharZero (ResidueField V)]

private theorem finite_parity : Finite (Lˣ ⧸ evenSubgroup V) := by
  let S := evenSubgroup V
  let Q := Additive (Lˣ ⧸ S)
  let q (x : Lˣ) : Q := Additive.ofMul (QuotientGroup.mk' S x)
  have hq : Function.Surjective q := Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective S)
  have hz (x : Lˣ) : q x = 0 ↔ EvenAt V x := QuotientGroup.eq_one_iff (N := S) x
  let : Module (ZMod 2) Q := AddCommGroup.zmodModule (G := Q) (n := 2) fun a ↦ by
    obtain ⟨x, rfl⟩ := hq a
    have h : q (x ^ 2) = 0 := (hz _).mpr
      ⟨x⁻¹, by rw [inv_pow, mul_inv_cancel]; exact V.unitGroup.one_mem⟩
    rw [two_nsmul]
    simp only [q, sq, map_mul, ofMul_mul] at h
    exact h
  suffices Module.Finite (ZMod 2) Q from Module.finite_of_finite (ZMod 2) (M := Q)
  apply Module.rank_lt_aleph0_iff.mp
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ L)
  by_contra! hn
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := d + 1)
    (Cardinal.natCast_lt_aleph0.le.trans hn)
  choose x hx using fun i ↦ hq (v i)
  have hi : SquareIndependent V x := by
    intro e a ha i
    have he : q (∏ j, x j ^ e j) = 0 := (hz _).mpr ⟨a, ha⟩
    have ht : ∑ j, (e j : ZMod 2) • v j = 0 := by
      have hsum : ∑ j, e j • q (x j) = 0 := by
        simpa only [q, map_prod, ofMul_prod, map_zpow, ofMul_zpow] using he
      refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) hsum
      rw [← hx]
      exact Int.cast_smul_eq_zsmul (ZMod 2) (e j) (q (x j))
    simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (Fintype.linearIndependent_iff.mp hv _ ht i)
  have h := hi.independent.le_trdeg
  rw [hd, Nat.cast_le] at h
  omega

/-- Along an infinite subsequence every ratio to the initial element
has even value, for any value group of a field of finite transcendence degree. -/
theorem even_subsequence (y : ℕ → Lˣ) :
    ∃ f : ℕ ↪ ℕ, ∀ n, EvenAt V (y (f n) / y (f 0)) := by
  classical
  have := finite_parity V
  let g := (QuotientGroup.mk' (evenSubgroup V)) ∘ y
  obtain ⟨a, h⟩ := Finite.exists_infinite_fiber g
  let e := Infinite.natEmbedding (g ⁻¹' {a})
  refine ⟨e.trans (Function.Embedding.subtype _), fun n ↦ ?_⟩
  exact (QuotientGroup.eq_iff_div_mem (N := evenSubgroup V)).mp
    ((show g (e n) = a from (e n).property).trans (show g (e 0) = a from (e 0).property).symm)

end Nyll.NeukirchUchida.Horizontal
