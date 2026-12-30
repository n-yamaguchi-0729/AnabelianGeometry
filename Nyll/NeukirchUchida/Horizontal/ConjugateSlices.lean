/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Matched
public import Mathlib.Order.Filter.FilterProduct

/-!
# Simultaneous conjugate specializations

Only finitely many conjugate places are prescribed in each test. Choosing
a single ultrafilter turns the finite demands into simultaneous eventual
conditions for every conjugate and every field element.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter

variable {K A L B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero A]

/-- Specializations matched after any finite set of changes of coordinates. -/
def HasConjugateSlices (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : Prop :=
  ∀ t : A, Transcendental ℚ t → ∀ s : Set A, s.Finite → ∀ u : Set B, u.Finite →
    ∀ T : Set Gal(A/ℚ), T.Finite →
      ∀ᶠ k : ℕ in atTop, ∃ U : ValuationSubring A, t - 2 ^ k ∈ U.nonunits ∧ s ⊆ U ∧
        ∀ g ∈ T, ∃ P : Matched φ, P.U = U.comap g.toRingEquiv.toRingHom ∧ u ⊆ P.W

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Adjoin the identity to the finite list of coordinates. This makes
the base valuation part of a matched pair as well. -/
theorem HasConjugateSlices.family (h : HasConjugateSlices φ)
    {t : A} (ht : Transcendental ℚ t) {s : Set A} (hs : s.Finite)
    {u : Set B} (hu : u.Finite) {T : Set Gal(A/ℚ)} (hT : T.Finite) :
    ∀ᶠ k : ℕ in atTop, ∃ P : Gal(A/ℚ) → Matched φ,
      t - 2 ^ k ∈ (P 1).U.nonunits ∧ s ⊆ (P 1).U ∧
      ∀ g ∈ T, (P g).U = (P 1).U.comap g.toRingEquiv.toRingHom ∧ u ⊆ (P g).W := by
  filter_upwards [h t ht s hs u hu _ (hT.insert 1)] with k hk
  obtain ⟨V, hv, hs', he⟩ := hk
  obtain ⟨Q, _⟩ := he 1 (Set.mem_insert _ _)
  have hex (g : Gal(A/ℚ)) : ∃ P : Matched φ, g ∈ insert 1 T →
      P.U = V.comap g.toRingEquiv.toRingHom ∧ u ⊆ P.W := by
    by_cases hg : g ∈ insert 1 T
    · obtain ⟨P, hp⟩ := he g hg
      exact ⟨P, fun _ ↦ hp⟩
    exact ⟨Q, fun e ↦ (hg e).elim⟩
  choose P hP using hex
  have h1 : (P 1).U = V :=
    ((hP 1 (Set.mem_insert _ _)).1).trans (SetLike.ext fun _ ↦ Iff.rfl)
  refine ⟨P, ?_⟩
  rw [h1]
  exact ⟨hv, hs', fun g hg ↦ hP g (Set.mem_insert_of_mem _ hg)⟩

end Nyll.NeukirchUchida.Horizontal
