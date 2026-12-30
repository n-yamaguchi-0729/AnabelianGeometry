/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelFiber
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAbelTransverse

/-! # Transversality and cardinality of the entire ordered Abel fiber -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] {n m : ℕ}
  {W : Divisor K F} {A : Fin 3 → Divisor K F} {C : Cells n → Divisor K F}

/-- All effective theta classes admit a presentation, including the special locus. -/
theorem OnTheta.presentations_nonempty (p : Place K F) {D : Divisor K F} (h : OnTheta D) :
    Nonempty (Presentations D) := by
  obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty p D).mp h.2
  have hd : degree E = ((genusFF K F - 1 : ℕ) : ℤ) := by
    have h₁ := (degree_of_mem_completeLinearSystem he).trans h.1
    have h₂ := degree_nonneg_of_nonneg he.1
    omega
  obtain ⟨t, ht⟩ := exists_tuple_sum_eq_of_effective he.1 hd
  change tupleDivisor t = E at ht
  exact ⟨⟨t, ht.symm ▸ he⟩⟩

/-- The distinguished points of ordered tuples exhaust the support. -/
theorem orderedSupport_surjective :
    Function.Surjective (fun x : OrderedSupport m A C => x.1) := by
  intro z
  exact ⟨⟨z, fun j => Classical.choice ((z.property.1 j).presentations_nonempty (z.val.1 j)),
    fun i => Classical.choice ((z.property.2 i).presentations_nonempty (z.val.2 i))⟩, rfl⟩

/-- Every nonempty support gives a nonempty fiber of the point map. -/
theorem abelFiber_nonempty (p : Place K F) (hs : (support m A C).Nonempty) :
    Nonempty (AbelFiber m p A C) := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨x, -⟩ := orderedSupport_surjective (m := m) (A := A) (C := C) ⟨y, hy⟩
  exact ⟨orderedSupportEquivAbelFiber p ⟨y, hy⟩ x⟩

/-- Finiteness of the point fiber suffices for finiteness of the support. -/
theorem finite_support_of_finite_abelFiber (p : Place K F) (hs : (support m A C).Nonempty)
    (hf : Finite (AbelFiber m p A C)) : (support m A C).Finite := by
  let e := orderedSupportEquivAbelFiber p hs
  have : Finite (OrderedSupport m A C) := Finite.of_injective e e.injective
  exact Set.finite_coe_iff.mp (Finite.of_surjective _ orderedSupport_surjective)

/-- The ordering factor on admissible fibers is constant. -/
theorem Admissible.card_abelFiber (p : Place K F) (h : Admissible m A C)
    (hs : (support m A C).Nonempty) :
    Nat.card (AbelFiber m p A C) =
      (support m A C).ncard * Nat.card (Orderings (genusFF K F) n) :=
  (Nat.card_congr (orderedSupportEquivAbelFiber p hs).symm).trans (h.card_orderedSupport p)

variable [Algebra.EssFiniteType K F]

/-- The entire fiber is transverse exactly when every point of the integral
Abel fiber satisfies the linear test. -/
theorem transverseFiber_iff_abelFiber (hm : (m : K) = 0) (hw : IsCanonicalClass W)
    (p : Place K F) (hs : (support m A C).Nonempty) :
    TransverseFiber m W A C ↔ ∀ u : AbelFiber m p A C, AbelIndependent m W u.val := by
  constructor
  · intro h u
    obtain ⟨x, rfl⟩ := (orderedSupportEquivAbelFiber p hs).surjective u
    exact (abelIndependent_orderedPoints_iff hm hw x).mpr (h.2 _ _ x.1.property)
  · intro h
    refine ⟨hs, fun P Z ht => ?_⟩
    let z : support m A C := ⟨(P, Z), ht⟩
    obtain ⟨x, hx⟩ := orderedSupport_surjective z
    have he := (abelIndependent_orderedPoints_iff hm hw x).mp
      (h (orderedSupportEquivAbelFiber p hs x))
    change x.1 = z at hx
    rw [hx] at he
    exact he

end AlgebraicCurve.Divisor.ThetaCycle
