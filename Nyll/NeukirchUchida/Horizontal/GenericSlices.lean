/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ConjugateSlices

/-!
# A single filter of simultaneous conjugate specializations
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter

variable {K A L B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero A] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- At one ultrafilter of matched places, every prescribed coordinate
change is eventually available, with simultaneous integrality on both sides. -/
structure GenericSlices (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (u : Ultrafilter (Gal(A/ℚ) → Matched φ)) : Prop where
  /-- Eventual integrality of each element on the left. -/
  left : ∀ x : A, ∀ᶠ P in u.toFilter, x ∈ (P 1).U
  /-- Eventual integrality of each element on each right-hand conjugate. -/
  right : ∀ g : Gal(A/ℚ), ∀ y : B, ∀ᶠ P in u.toFilter, y ∈ (P g).W
  /-- Each coordinate change acts on the left-hand places as specified. -/
  comap : ∀ g : Gal(A/ℚ), ∀ᶠ P in u.toFilter,
    (P g).U = (P 1).U.comap g.toRingEquiv.toRingHom

/-- Finite conjugate specializations yield one ultrafilter for the full tower. -/
theorem HasConjugateSlices.generic (h : HasConjugateSlices φ)
    {t : A} (ht : Transcendental ℚ t) :
    ∃ u, GenericSlices φ u := by
  classical
  let I := Finset A × Finset B × Finset Gal(A/ℚ)
  have ex (a : I) := (h.family ht a.1.finite_toSet a.2.1.finite_toSet a.2.2.finite_toSet).exists
  choose k p _ hs he using ex
  let f := Filter.map p atTop
  refine ⟨Ultrafilter.of f, ?_, ?_, ?_⟩
  · intro x
    apply Eventually.filter_mono (Ultrafilter.of_le f)
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop (({x}, ∅, ∅) : I)] with a ha
    exact hs a (ha.1 (Finset.mem_singleton_self _))
  · intro g y
    apply Eventually.filter_mono (Ultrafilter.of_le f)
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop ((∅, {y}, {g}) : I)] with a ha
    exact (he a g (ha.2.2 (Finset.mem_singleton_self _))).2 (ha.2.1 (Finset.mem_singleton_self _))
  intro g
  apply Eventually.filter_mono (Ultrafilter.of_le f)
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop ((∅, ∅, {g}) : I)] with a ha
  exact (he a g (ha.2.2 (Finset.mem_singleton_self _))).1

end Nyll.NeukirchUchida.Horizontal
