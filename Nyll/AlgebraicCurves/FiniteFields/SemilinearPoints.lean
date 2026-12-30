/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.NumberTheory.Drinfeld.Chebotarev.SemilinearWeilBound
public import Mathlib.Tactic.Linarith

/-! # Frobenius twists away from a finite set -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.WeilBound Stacks.EtaleCohomology Stacks.Drinfeld

namespace AlgebraicCurve

private theorem exists_large_twist {q n : ℕ} (hq : 1 < q) (hn : 0 < n) (g b : ℕ) :
    ∃ j : ℕ, ∀ t : ℕ,
      |(t : ℝ) - (q : ℝ) ^ (n * j + 1) - 1| ≤
        2 * g * (Real.sqrt q) ^ (n * j + 1) → b < t := by
  have hs : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt zero_le_one]
    rw [one_pow]
    exact_mod_cast hq
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * (g : ℝ) + b) hs
  refine ⟨j, fun t ht ↦ ?_⟩
  let m := n * j + 1
  have he : (q : ℝ) ^ m = Real.sqrt q ^ m * Real.sqrt q ^ m := by
    rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hle : j ≤ m := (Nat.le_mul_of_pos_left j hn).trans (Nat.le_succ _)
  have hb := hj.trans_le (pow_le_pow_right₀ hs.le hle)
  have hpos := one_le_pow₀ hs.le (n := m)
  have h := (abs_le.mp ht).1
  rw [he] at h
  have hb' : (b : ℝ) < t := by
    nlinarith [mul_lt_mul_of_pos_right hb (zero_lt_one.trans_le hpos),
      mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) b)]
  exact_mod_cast hb'

/-- An automorphism semilinear over the field of constants agrees with
a positive power of Frobenius at a point outside any finite set. -/
theorem exists_semilinear_point_avoiding
    {κ : Type u} [Field κ] [Finite κ] {Z : Scheme.{u}} (r : Z ⟶ Spec (.of κ))
    [IsProper r] [Smooth r] [IsCurve κ r] [GeometricallyIrreducible r]
    (p : ℕ) [Fact p.Prime] [CharP κ p] [CharP (AlgebraicClosure κ) p]
    (σ : Z ≅ Z) (E : ℕ) (hE : 0 < E)
    (hσ : σ.hom ≫ r = r ≫ Spec.map (CommRingCat.ofHom (iterateFrobenius κ p E)))
    {n : ℕ} (hn : 0 < n) (hσn : compPow σ.hom n = 𝟙 Z)
    {S : Set (fieldValuedPoints r (AlgebraicClosure κ))} (hS : S.Finite) :
    ∃ (m : ℕ), 0 < m ∧ ∃ z ∉ S, z.val ≫ σ.hom =
      Spec.map (CommRingCat.ofHom (iterateFrobenius (AlgebraicClosure κ) p (E * m))) ≫ z.val := by
  let _ := Fintype.ofFinite κ
  have hq : 1 < p ^ E := one_lt_pow₀ (Fact.out : p.Prime).one_lt hE.ne'
  obtain ⟨j, hj⟩ := exists_large_twist hq hn (genus r) (Nat.card S)
  let m := n * j + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m, hm, ?_⟩
  obtain ⟨e, _, he⟩ := FiniteField.card κ p
  let Ω := AlgebraicClosure κ
  let T := {z : fieldValuedPoints r Ω // z.val ≫ compPow σ.hom m =
    Spec.map (CommRingCat.ofHom (iterateFrobenius Ω p (E * m))) ≫ z.val}
  have hT : Nat.card S < Nat.card T :=
    hj _ (abs_natCard_semilinearFixed_sub_le r p e he σ E hE hσ hn hσn hm)
  by_contra! h
  have hs (z : T) : z.val ∈ S := by
    by_contra hne
    apply h z.val hne
    exact (congrArg (z.val.val ≫ ·) (compPow_mul_add_one σ.hom hσn j).symm).trans z.property
  have : Finite S := hS
  let f : T → S := fun z ↦ ⟨z.val, hs z⟩
  exact (not_le_of_gt hT) (Nat.card_le_card_of_injective f
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.val) h)))

end AlgebraicCurve
