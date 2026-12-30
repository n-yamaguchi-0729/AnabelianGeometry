/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.BoundedFermat
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.UniformPowers
public import Nyll.GaloisCohomology.FieldTheory.ConjugateSpaces
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.Data.Int.GCD

/-! # Uniform detection of constant quotients of conjugate Fermat points -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

namespace Fermat

variable {k : Type u} {E ι : Type*} [Field k] [Field E] [Algebra k E] [Fintype ι]

private theorem fg_box (g : ι → E) (n : ℕ) : (box k g n).FG := by
  let f (d : ι → Fin (n + 1)) := ∏ i, g i ^ (d i : ℕ)
  apply Submodule.fg_span
  apply (Set.finite_range f).subset
  exact fun _ ⟨d, hd, he⟩ ↦ ⟨fun i ↦ ⟨d i, Nat.lt_succ_of_le (hd i)⟩, he⟩

variable (k) [PerfectField k] (F : Type*) [Field F] [Algebra k F] [Algebra F E]
    [IsScalarTower k F E] [Algebra.IsAlgebraic F E]
    [Algebra.EssFiniteType (algebraicClosure k E) E]

local notation "C" => algebraicClosure k E

/-- A single large prime-to-characteristic power test detects constant
quotients on every conjugate of every Fermat point. There is no bound
on the Frobenius depth of the input point. -/
theorem conjugate_bound (p : ℕ) [Fact p.Prime] [CharP E p] :
    ∃ M : ℕ, ∀ x y : E, x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) = 1 →
      ∀ (σ : Gal(E/F)) (n : ℕ), p.Coprime n → M < n →
        (∃ w : E, w ^ n = σ x / x) → IsAlgebraic k (σ x / x) := by
  have : PerfectField C := Algebra.IsAlgebraic.perfectField k
  obtain ⟨s, hs⟩ := fg_top C E
  let g := (Subtype.val : s → E)
  have hg : adjoin C (Set.range g) = ⊤ := by
    unfold g
    rw [Subtype.range_coe]
    exact hs
  obtain ⟨d, hd⟩ := bounded_orbits hg p
  have hW := fg_box (k := C) g d
  obtain ⟨V, hv, hV⟩ := FieldTheory.exists_fg_conjugates F hW
  obtain ⟨M, hM⟩ := AlgebraicCurve.uniform_power_bound (hv.mul hW)
  refine ⟨M, fun x y h σ n hn hmn hw ↦ ?_⟩
  obtain ⟨a, z, hz, hz', ha, i, rfl⟩ := hd x y h
  rw [map_pow, ← div_pow] at hw ⊢
  apply IsAlgebraic.pow
  by_cases he : a = 0
  · rw [he, div_zero]
    exact isAlgebraic_zero
  obtain ⟨w, hw'⟩ := (pow_mem_range_pow_of_coprime (hn.pow_left i) (σ a / a)).mp hw
  have hc : IsAlgebraic C w := by
    by_contra ht
    have hne := mul_ne_zero ((map_ne_zero σ).mpr hz) (mul_ne_zero hz he)
    have hmul : w ^ n * (σ z * (z * a)) = σ (z * a) * z := by
      rw [show w ^ n = σ a / a from hw', map_mul, ← mul_assoc (σ z),
        mul_comm (σ z * z) a, ← mul_assoc, div_mul_cancel₀ _ he,
        mul_left_comm (σ a), ← mul_assoc]
    have h₁ := Submodule.mul_mem_mul (hV σ z hz') ha
    exact hmn.not_ge (hM ht hne h₁ (hmul.symm ▸ Submodule.mul_mem_mul (hV σ _ ha) hz'))
  rw [← show w ^ n = σ a / a from hw']
  exact (hc.restrictScalars k).pow n

end Fermat

end Nyll.NeukirchUchida.Positive
