/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeneratedEmbedding
public import Nyll.ValuedFieldTheory.Valuation.Subring.NonunitFibre
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Recovering relations from constant specializations of generators -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter

variable {κ A B k : Type*} [Field A] [Field B] [Field k]

private theorem relation_at_centres {I : Type*} {l : Filter I}
    (U : I → ValuationSubring A) (W : I → ValuationSubring B)
    (i : k →+* A) (j : k →+* B) (hi : ∀ w c, i c ∈ U w) (hj : ∀ w c, j c ∈ W w)
    (x : κ → B) (y : κ → A)
    (h : ∀ t, ∀ᶠ w in l, ∃ c : k,
      x t - j c ∈ (W w).nonunits ∧ y t - i c ∈ (U w).nonunits)
    {z : B × A} (hz : z ∈ Subring.closure (Set.range fun t ↦ (x t, y t))) :
    ∀ᶠ w in l, ∃ c : k, z.1 - j c ∈ (W w).nonunits ∧ z.2 - i c ∈ (U w).nonunits := by
  induction hz using Subring.closure_induction with
  | mem _ h' =>
    obtain ⟨t, rfl⟩ := h'
    exact h t
  | zero =>
    refine Eventually.of_forall fun w ↦ ⟨0, ?_, ?_⟩
    · change (0 : B) - j 0 ∈ (W w).nonunits
      rw [map_zero, sub_self]
      exact (W w).nonunits.zero_mem
    change (0 : A) - i 0 ∈ (U w).nonunits
    rw [map_zero, sub_self]
    exact (U w).nonunits.zero_mem
  | one =>
    refine Eventually.of_forall fun w ↦ ⟨1, ?_, ?_⟩
    · change (1 : B) - j 1 ∈ (W w).nonunits
      rw [map_one, sub_self]
      exact (W w).nonunits.zero_mem
    change (1 : A) - i 1 ∈ (U w).nonunits
    rw [map_one, sub_self]
    exact (U w).nonunits.zero_mem
  | add _ _ _ _ hu hv =>
    filter_upwards [hu, hv] with w hw hw'
    obtain ⟨a, ha, hb⟩ := hw
    obtain ⟨b, hc, hd⟩ := hw'
    refine ⟨a + b, ?_, ?_⟩
    · rw [map_add]; exact (W w).add_sub_add_mem_nonunits ha hc
    rw [map_add]; exact (U w).add_sub_add_mem_nonunits hb hd
  | neg _ _ hu =>
    filter_upwards [hu] with w hw
    obtain ⟨a, ha, hb⟩ := hw
    refine ⟨-a, ?_, ?_⟩
    · rw [map_neg]; exact (W w).neg_sub_neg_mem_nonunits ha
    rw [map_neg]; exact (U w).neg_sub_neg_mem_nonunits hb
  | mul _ _ _ _ hu hv =>
    filter_upwards [hu, hv] with w hw hw'
    obtain ⟨a, ha, hb⟩ := hw
    obtain ⟨b, hc, hd⟩ := hw'
    refine ⟨a * b, ?_, ?_⟩
    · rw [map_mul]; exact (W w).mul_sub_mul_mem_nonunits ha hc (hj _ _) (hj _ _)
    rw [map_mul]; exact (U w).mul_sub_mul_mem_nonunits hb hd (hi _ _) (hi _ _)

/-- When finite collections of functions can be specialized to
constants on either side, the constant fibres of a generating set
suffice to recover all its algebraic relations. No comparison of
the two full residue fields is needed. -/
theorem embedding_of_constant_fibres {I : Type*} (U : I → ValuationSubring A)
    (W : I → ValuationSubring B) (i : k →+* A) (j : k →+* B)
    (hi : ∀ w c, i c ∈ U w) (hj : ∀ w c, j c ∈ W w)
    (ha : ∀ s : Set A, s.Finite → ∃ w, ∀ a ∈ s, ∃ c : k, a - i c ∈ (U w).nonunits)
    (hb : ∀ s : Set B, s.Finite → ∃ w, ∀ b ∈ s, ∃ c : k, b - j c ∈ (W w).nonunits)
    (x : κ → B) (y : κ → A) (hgen : Subfield.closure (Set.range x) = ⊤)
    (h : ∀ w t c, x t - j c ∈ (W w).nonunits ↔ y t - i c ∈ (U w).nonunits) :
    ∃ e : B →+* A, ∀ t, e (x t) = y t := by
  classical
  apply embedding_of_relations x y hgen
  intro z hz
  constructor
  · intro h₀
    choose v hv using fun s : Finset A ↦ ha _ s.finite_toSet
    have hex (t : κ) : ∀ᶠ s : Finset A in atTop, ∃ c : k,
        x t - j c ∈ (W (v s)).nonunits ∧ y t - i c ∈ (U (v s)).nonunits := by
      filter_upwards [eventually_ge_atTop ({y t} : Finset A)] with s hs
      obtain ⟨a, ha⟩ := hv s _ (hs (Finset.mem_singleton_self _))
      exact ⟨a, (h _ _ _).mpr ha, ha⟩
    have hr := relation_at_centres (l := atTop) (U ∘ v) (W ∘ v) i j
      (fun s ↦ hi (v s)) (fun s ↦ hj (v s)) x y hex hz
    obtain ⟨s, hs, c, hc, he⟩ :=
      ((eventually_ge_atTop ({z.2⁻¹} : Finset A)).and hr).exists
    rw [h₀, zero_sub] at hc
    have h' := (W (v s)).nonunits.neg_mem hc
    rw [neg_neg] at h'
    have hc₀ := (W (v s)).eq_zero_of_map_mem_nonunits j (hj _) h'
    rw [hc₀, map_zero, sub_zero] at he
    obtain ⟨a, ha⟩ := hv s _ (hs (Finset.mem_singleton_self _))
    exact ((U (v s)).mem_nonunits_iff_or.mp he).resolve_right
      (fun e ↦ e ((U (v s)).mem_of_sub_mem_nonunits ha (hi _ a)))
  intro h₀
  choose v hv using fun s : Finset B ↦ hb _ s.finite_toSet
  have hex (t : κ) : ∀ᶠ s : Finset B in atTop, ∃ c : k,
      x t - j c ∈ (W (v s)).nonunits ∧ y t - i c ∈ (U (v s)).nonunits := by
    filter_upwards [eventually_ge_atTop ({x t} : Finset B)] with s hs
    obtain ⟨a, ha⟩ := hv s _ (hs (Finset.mem_singleton_self _))
    exact ⟨a, ha, (h _ _ _).mp ha⟩
  have hr := relation_at_centres (l := atTop) (U ∘ v) (W ∘ v) i j
    (fun s ↦ hi (v s)) (fun s ↦ hj (v s)) x y hex hz
  obtain ⟨s, hs, c, hc, he⟩ :=
    ((eventually_ge_atTop ({z.1⁻¹} : Finset B)).and hr).exists
  rw [h₀, zero_sub] at he
  have h' := (U (v s)).nonunits.neg_mem he
  rw [neg_neg] at h'
  have hc₀ := (U (v s)).eq_zero_of_map_mem_nonunits i (hi _) h'
  rw [hc₀, map_zero, sub_zero] at hc
  obtain ⟨a, ha⟩ := hv s _ (hs (Finset.mem_singleton_self _))
  exact ((W (v s)).mem_nonunits_iff_or.mp hc).resolve_right
    (fun e ↦ e ((W (v s)).mem_of_sub_mem_nonunits ha (hj _ a)))

end Nyll.NeukirchUchida.Positive
