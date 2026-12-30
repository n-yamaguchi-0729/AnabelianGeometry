/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.OpenRecognition
public import Nyll.NeukirchUchida.Positive.Limits

/-! # Independent finite tests by point stabilizers -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K]
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include k in
/-- A simultaneous test on every finite set suffices. Different
tests may use unrelated field maps. They are required to respect
point stabilizers by inclusion, without any equality of actions. -/
theorem realization_iff_finite_stabilizers :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ s : Finset B, ∃ e : B ≃+* A, ∀ b ∈ s, ∀ g : Gal(A/K),
        φ g b = b → g (e b) = e b := by
  classical
  refine ⟨fun ⟨e, he⟩ _ ↦ ⟨e, fun b _ g ↦ (realization_iff_stabilizers k φ e).mp he g b⟩,
    fun h ↦ ?_⟩
  choose f hf using h
  let u := Ultrafilter.of (atTop : Filter (Finset B))
  have hs (b : B) : ∀ᶠ s in (u : Filter (Finset B)), ∀ g : Gal(A/K),
      φ g b = b → g (f s b) = f s b := by
    apply Ultrafilter.of_le (atTop : Filter (Finset B))
    filter_upwards [eventually_ge_atTop ({b} : Finset B)] with s ht
    exact hf s b (ht (Finset.mem_singleton_self b))
  obtain h₀ | ⟨p, hp, hc⟩ := CharP.exists' k
  · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact False.elim (not_finite k)
  obtain ⟨d, w, hw, hd⟩ := limit_of_stabilizers (k := k) (p := p) hs
  refine ⟨d, (realization_iff_stabilizers k φ d).mpr ?_⟩
  intro g b hb
  obtain ⟨s, hfix, he⟩ := ((hs b).and (hd b)).exists
  rw [← he]
  exact (hw s g.toRingEquiv _).symm.trans (congrArg (w s) (hfix g hb))

end Nyll.NeukirchUchida.Positive
