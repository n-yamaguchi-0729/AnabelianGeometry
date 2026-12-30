/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeneratedEmbedding
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Reconstruction from residues of generators -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {ι κ A B : Type*} [Field A] [Field B]

private theorem finite_relations {R : Type*} [CommRing R]
    (f : κ → R) {z : R} (hz : z ∈ Subring.closure (Set.range f)) :
    ∃ s : Set κ, s.Finite ∧ z ∈ Subring.closure (Set.range fun c : s ↦ f c) := by
  let T (s : Set κ) := Subring.closure (Set.range fun c : s ↦ f c)
  have hm : Monotone T := by
    intro s t h
    apply Subring.closure_mono
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨_, h c.property⟩, rfl⟩
  induction hz using Subring.closure_induction with
  | mem _ h =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨_, Set.finite_singleton c, Subring.subset_closure ⟨⟨c, rfl⟩, rfl⟩⟩
  | zero => exact ⟨_, Set.finite_empty, zero_mem _⟩
  | one => exact ⟨_, Set.finite_empty, one_mem _⟩
  | neg _ _ h =>
    obtain ⟨s, hs, hx⟩ := h
    exact ⟨s, hs, neg_mem hx⟩
  | add _ _ _ _ h g =>
    obtain ⟨s, hs, hx⟩ := h
    obtain ⟨t, ht, hy⟩ := g
    exact ⟨_, hs.union ht, add_mem (hm Set.subset_union_left hx) (hm Set.subset_union_right hy)⟩
  | mul _ _ _ _ h g =>
    obtain ⟨s, hs, hx⟩ := h
    obtain ⟨t, ht, hy⟩ := g
    exact ⟨_, hs.union ht, mul_mem (hm Set.subset_union_left hx) (hm Set.subset_union_right hy)⟩

private theorem compatible_pair (U : ValuationSubring A) (W : ValuationSubring B)
    {C : Type*} [CommRing C] (r : W →+* C) (t : U →+* C)
    (x : κ → B) (y : κ → A) (hx : ∀ c, x c ∈ W) (hy : ∀ c, y c ∈ U)
    (he : ∀ c, r ⟨x c, hx c⟩ = t ⟨y c, hy c⟩)
    {z : B × A} (hz : z ∈ Subring.closure (Set.range fun c ↦ (x c, y c))) :
    ∃ hb : z.1 ∈ W, ∃ ha : z.2 ∈ U, r ⟨z.1, hb⟩ = t ⟨z.2, ha⟩ := by
  induction hz using Subring.closure_induction with
  | mem _ h =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨hx c, hy c, he c⟩
  | zero => exact ⟨W.zero_mem, U.zero_mem, (map_zero r).trans (map_zero t).symm⟩
  | one => exact ⟨W.one_mem, U.one_mem, (map_one r).trans (map_one t).symm⟩
  | add u v _ _ hu hv =>
    obtain ⟨b, a, h⟩ := hu
    obtain ⟨d, c, h'⟩ := hv
    exact ⟨W.add_mem _ _ b d, U.add_mem _ _ a c,
      (map_add r ⟨u.1, b⟩ ⟨v.1, d⟩).trans <|
        (congrArg₂ (· + ·) h h').trans (map_add t ⟨u.2, a⟩ ⟨v.2, c⟩).symm⟩
  | neg u _ hu =>
    obtain ⟨b, a, h⟩ := hu
    exact ⟨W.neg_mem _ b, U.neg_mem _ a,
      (map_neg r ⟨u.1, b⟩).trans ((congrArg Neg.neg h).trans (map_neg t ⟨u.2, a⟩).symm)⟩
  | mul u v _ _ hu hv =>
    obtain ⟨b, a, h⟩ := hu
    obtain ⟨d, c, h'⟩ := hv
    exact ⟨W.mul_mem _ _ b d, U.mul_mem _ _ a c,
      (map_mul r ⟨u.1, b⟩ ⟨v.1, d⟩).trans <|
        (congrArg₂ (· * ·) h h').trans (map_mul t ⟨u.2, a⟩ ⟨v.2, c⟩).symm⟩

private theorem zero_of_integral_inverse (U : ValuationSubring A)
    {C : Type*} [CommRing C] [Nontrivial C] (t : U →+* C) {a : A}
    (ha : a ∈ U) (hi : a⁻¹ ∈ U) (h : t ⟨a, ha⟩ = 0) : a = 0 := by
  by_contra hn
  have he : (⟨a, ha⟩ : U) * ⟨a⁻¹, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hn)
  have h' := congrArg t he
  rw [map_mul, h, zero_mul, map_one] at h'
  exact zero_ne_one h'

/-- Suppose finite sets on either side are regular at some place.
Testing the residues of a generating tuple at all pairs of places
where the tuple is regular suffices to give a field embedding.
Regularity must agree for the tuple, and the reductions can land
in any common nontrivial ring. -/
theorem embedding_of_residue_generators
    (U : ι → ValuationSubring A) (W : ι → ValuationSubring B)
    (ha : ∀ s : Set A, s.Finite → ∃ i, s ⊆ U i)
    (hb : ∀ s : Set B, s.Finite → ∃ i, s ⊆ W i)
    {C : ι → Type*} [∀ i, CommRing (C i)] [∀ i, Nontrivial (C i)]
    (r : ∀ i, W i →+* C i) (t : ∀ i, U i →+* C i)
    (x : κ → B) (y : κ → A) (hgen : Subfield.closure (Set.range x) = ⊤)
    (hint : ∀ i c, x c ∈ W i ↔ y c ∈ U i)
    (he : ∀ i c, ∀ hx : x c ∈ W i, ∀ hy : y c ∈ U i, r i ⟨x c, hx⟩ = t i ⟨y c, hy⟩) :
    ∃ e : B →+* A, ∀ c, e (x c) = y c := by
  apply embedding_of_relations x y hgen
  intro z hz
  obtain ⟨s, hs, hz'⟩ := finite_relations _ hz
  have : Finite s := hs.to_subtype
  have hc (i : ι) (h : ∀ c : s, y c ∈ U i) :=
    compatible_pair (U i) (W i) (r i) (t i) (fun c : s ↦ x c) (fun c : s ↦ y c)
      (fun c ↦ (hint i c).mpr (h c)) h (fun c ↦ he i c _ _) hz'
  constructor
  · intro h
    obtain ⟨i, hi⟩ := ha _ ((Set.finite_range fun c : s ↦ y c).insert z.2⁻¹)
    obtain ⟨b, a, e⟩ := hc i (fun c ↦ hi (Or.inr ⟨c, rfl⟩))
    have hb₀ : (⟨z.1, b⟩ : W i) = 0 := Subtype.ext h
    apply zero_of_integral_inverse (U i) (t i) a (hi (Or.inl rfl))
    rw [← e, hb₀, map_zero]
  intro h
  obtain ⟨i, hi⟩ := hb _ ((Set.finite_range fun c : s ↦ x c).insert z.1⁻¹)
  obtain ⟨b, a, e⟩ := hc i (fun c ↦ (hint i c).mp (hi (Or.inr ⟨c, rfl⟩)))
  have ha₀ : (⟨z.2, a⟩ : U i) = 0 := Subtype.ext h
  apply zero_of_integral_inverse (W i) (r i) b (hi (Or.inl rfl))
  rw [e, ha₀, map_zero]

end Nyll.NeukirchUchida.Positive
