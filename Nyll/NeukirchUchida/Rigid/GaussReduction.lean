/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Lifts

/-! # Reduction of rational expressions at a transcendental residue -/

public section

namespace Nyll.NeukirchUchida.Rigid

open Polynomial IntermediateField IsLocalRing

variable {E : Type*} [Field E] (V : ValuationSubring E) {x y : V}
    {k : Type*} [Field k] [Algebra k (ResidueField V)]

private theorem max_coeff (P Q : E[X]) (hq : Q ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ (c ∈ Set.range P.coeff ∨ c ∈ Set.range Q.coeff) ∧
      ∀ n, V.valuation (P.coeff n) ≤ V.valuation c ∧ V.valuation (Q.coeff n) ≤ V.valuation c := by
  classical
  let s := P.support.image P.coeff ∪ Q.support.image Q.coeff
  have he : Q.leadingCoeff ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (natDegree_mem_support_of_ne_zero hq))
  obtain ⟨c, hc, hm⟩ := Finset.exists_max_image s V.valuation ⟨_, he⟩
  have hc₀ := (V.valuation.pos_iff.mpr (leadingCoeff_ne_zero.mpr hq)).trans_le (hm _ he)
  refine ⟨c, V.valuation.pos_iff.mp hc₀, ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · rcases Finset.mem_union.mp hc with h | h <;>
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp h
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
  · by_cases hn : P.coeff n = 0
    · rw [hn, map_zero]; exact hc₀.le
    exact hm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr hn)))
  · by_cases hn : Q.coeff n = 0
    · rw [hn, map_zero]; exact hc₀.le
    exact hm _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_support_iff.mpr hn)))

private theorem scaled_eval (x : V) (P : E[X]) {c : E} (hc : c ≠ 0)
    (hmax : ∀ n, V.valuation (P.coeff n) ≤ V.valuation c)
    (hred : ∀ n (a : V), (a : E) = P.coeff n / c →
      residue V a ∈ Set.range (algebraMap k (ResidueField V))) :
    ∃ (z : V) (p : k[X]), (z : E) = P.eval (x : E) / c ∧
      residue V z = aeval (residue V x) p ∧ (c ∈ Set.range P.coeff → p ≠ 0) := by
  have h : C c⁻¹ * P ∈ Polynomial.lifts V.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    rw [coeff_C_mul, inv_mul_eq_div]
    refine ⟨⟨_, (V.valuation_le_one_iff _).mp ?_⟩, rfl⟩
    change V.valuation (P.coeff n / c) ≤ 1
    rw [map_div₀, div_le_one₀ (V.valuation.pos_iff.mpr hc)]
    exact hmax n
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).mp h
  have he (n : ℕ) : (Q.coeff n : E) = P.coeff n / c := by
    change V.subtype (Q.coeff n) = _
    rw [← coeff_map, hQ, coeff_C_mul, inv_mul_eq_div]
  have h' : Q.map (residue V) ∈ Polynomial.lifts (algebraMap k (ResidueField V)) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    rw [coeff_map]
    exact hred _ _ (he n)
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).mp h'
  refine ⟨Q.eval x, p, ?_, ?_, ?_⟩
  · change V.subtype (Q.eval x) = _
    rw [← eval₂_at_apply, ← eval_map, hQ, eval_mul, eval_C, inv_mul_eq_div]
    rfl
  · rw [← eval_map_algebraMap, hp, eval_map, eval₂_at_apply]
  · rintro ⟨n, rfl⟩ rfl
    have h₁ : Q.coeff n = 1 := Subtype.ext ((he n).trans (div_self hc))
    have h₂ := congrArg (fun R : (ResidueField V)[X] ↦ R.coeff n) hp
    simp only [coeff_map, coeff_zero, map_zero, h₁, map_one, zero_ne_one] at h₂

/-- Rational expressions in `x` reduce to rational expressions in its
residue if all integral coefficient ratios reduce into the base field. -/
theorem residue_rational (hx : Transcendental k (residue V x))
    {P Q : E[X]} (hq : Q.eval (x : E) ≠ 0) (he : (y : E) * Q.eval (x : E) = P.eval (x : E))
    (s : Set E) (hs : ∀ i, P.coeff i ∈ s ∧ Q.coeff i ∈ s)
    (hred : ∀ a ∈ s, ∀ b ∈ s, b ≠ 0 → ∀ d : V, (d : E) = a / b →
      residue V d ∈ Set.range (algebraMap k (ResidueField V))) :
    residue V y ∈ k⟮residue V x⟯ := by
  obtain ⟨c, hc, hc', hmax⟩ := max_coeff V P Q (fun h ↦ hq (by rw [h, eval_zero]))
  have hsc : c ∈ s := by
    rcases hc' with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact (hs n).1
    · exact (hs n).2
  obtain ⟨a, p, ha, hp, hp'⟩ := scaled_eval V x P hc (fun n ↦ (hmax n).1)
    (fun i ↦ hred _ (hs i).1 _ hsc hc)
  obtain ⟨b, q, hb, hq, hq'⟩ := scaled_eval V x Q hc (fun n ↦ (hmax n).2)
    (fun i ↦ hred _ (hs i).2 _ hsc hc)
  have hr : y * b = a := by
    apply Subtype.ext
    change (y : E) * (b : E) = (a : E)
    rw [ha, hb, ← mul_div_assoc, he]
  have hf := congrArg (residue V) hr
  rw [map_mul, hp, hq] at hf
  have hin : ∀ p : k[X], aeval (residue V x) p = 0 → p = 0 :=
    fun p h ↦ (transcendental_iff_injective.mp hx) (h.trans (map_zero _).symm)
  have hn : aeval (residue V x) q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hf
    exact hc'.elim (fun h ↦ hp' h (hin p hf.symm)) fun h ↦ hq' h (hin q hz)
  exact (mem_adjoin_simple_iff k _).mpr ⟨p, q, (eq_div_iff hn).mpr hf⟩

end Nyll.NeukirchUchida.Rigid
