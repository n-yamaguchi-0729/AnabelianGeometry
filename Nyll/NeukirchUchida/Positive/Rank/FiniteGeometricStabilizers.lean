/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.FiniteGeometricQuotients
public import Nyll.NeukirchUchida.Positive.Rank.DivisorAction
public import Nyll.NeukirchUchida.Positive.Rank.FiniteStabilizers

/-! # Finite recognition by geometric point stabilizers -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    [Algebra k A] [IsScalarTower k K A] (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "G" => IntermediateField.fixingSubgroup (constantExtension k K A)

include l in
/-- The inclusion of the geometric stabilizers of finitely many
points forces inclusion of the full arithmetic stabilizer of any
prescribed point. This implication does not need surjectivity. -/
theorem exists_finite_geometric_stabilizer_test (x : B) :
    ∃ s : Finset B, ∀ e : B →+* A,
      (∀ b ∈ s, ∀ t ∈ G, φ t b = b → t (e b) = e b) →
      ∀ g : Gal(A/K), φ g x = x → g (e x) = e x := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_geometric_quotient_test k l φ x
  obtain ⟨r, hr⟩ := exists_finite_geometric_quotient_test k l φ (x + 1)
  refine ⟨s ∪ r, fun e h g hg ↦ ?_⟩
  by_cases hx : IsAlgebraic k (e x)
  · have hm : e x ∈ separableClosure k A := mem_separableClosure_iff.mpr
      (PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral))
    rcases (mem_constants_iff k _).mp hm with he | ⟨n, hn, he⟩
    · rw [he, map_zero]
    obtain ⟨q, -, ha, hb⟩ := common_torsion_power k l φ g hn
    have he' : x ^ n = 1 := e.injective (by rw [map_pow, he, map_one])
    rw [ha _ he, ← map_pow, ← hb _ he', hg]
  apply fixed_of_algebraic_ratios k g hx
  · exact mem_algebraicClosure_iff.mpr
      (hs e (fun b hb ↦ h b (Finset.mem_union_left _ hb)) g hg)
  have hm := hr e (fun b hb ↦ h b (Finset.mem_union_right _ hb)) g
    (by rw [map_add, hg, map_one])
  rw [map_add, map_one] at hm
  exact mem_algebraicClosure_iff.mpr hm

include l in
/-- Independent finite tests on the geometric kernel already
characterize realization of the specified arithmetic isomorphism. -/
theorem realization_iff_finite_geometric :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ s : Finset B, ∃ e : B ≃+* A, ∀ b ∈ s, ∀ g ∈ G,
        φ g b = b → g (e b) = e b := by
  classical
  rw [realization_iff_finite_stabilizers k φ]
  constructor
  · intro h s
    obtain ⟨e, he⟩ := h s
    exact ⟨e, fun b hb g _ ↦ he b hb g⟩
  intro h s
  choose t ht using exists_finite_geometric_stabilizer_test k l φ
  obtain ⟨e, he⟩ := h (s.biUnion t)
  exact ⟨e, fun b hb ↦ ht b e.toRingHom fun a ha ↦
    he a (Finset.mem_biUnion.mpr ⟨b, hb, ha⟩)⟩

end Nyll.NeukirchUchida.Positive
