/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Translation
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Fixing one aperiodic element forces pointwise stabilization -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter

variable {ι A B : Type*} [Field A] [Field B] {p : ℕ} [Fact p.Prime]
    {u : Ultrafilter ι} {f : ι → B ≃+* A}

omit [Field A] in
private theorem select_value {s : Set A} (hs : s.Finite) {v : ι → A}
    (h : ∀ᶠ i in (u : Filter ι), v i ∈ s) : ∃ a, ∀ᶠ i in (u : Filter ι), v i = a := by
  have hv : ∀ᶠ i in (u : Filter ι), ∃ a ∈ s, v i = a :=
    h.mono (fun i hi ↦ ⟨_, hi, rfl⟩)
  obtain ⟨a, -, ha⟩ := (Ultrafilter.eventually_exists_mem_iff hs).mp hv
  exact ⟨a, ha⟩

private theorem periodic_values {x : B} (h : ¬ Aperiodic p x) (u : Ultrafilter ι)
    (f : ι → B ≃+* A) : ∃ a, ∀ᶠ i in (u : Filter ι), f i x = a :=
  select_value (finite_images_of_periodic (A := A) h)
    (Eventually.of_forall (fun i ↦ ⟨f i, rfl⟩))

variable [CharP A p]

/-- One coordinate has been fixed along the ultrafilter. Translating by
this coordinate cuts each of the remaining orbits down to a finite set.
Periodic elements and periodic sums are treated separately. -/
theorem eventually_constant {t : B} {a : A} (ht : Aperiodic p t)
    (ha : ∀ᶠ i in (u : Filter ι), f i t = a)
    (hf : ∀ x : B, ∃ b : A, ∀ᶠ i in (u : Filter ι), Related p (f i x) b)
    (x : B) : ∃ b : A, ∀ᶠ i in (u : Filter ι), f i x = b := by
  by_cases hx : Aperiodic p x
  · by_cases hy : Aperiodic p (t + x)
    · obtain ⟨b, hb⟩ := hf x
      obtain ⟨c, hc⟩ := hf (t + x)
      obtain ⟨i, hi, hi', hi''⟩ := (ha.and (hb.and hc)).exists
      have ha' : Aperiodic p a := hi ▸ ht.map (f i)
      apply select_value (ha'.finite_translates ((hx.map (f i)).related hi')
        ((hy.map (f i)).related hi''))
      filter_upwards [ha, hb, hc] with j hj hj' hj''
      rw [map_add, hj] at hj''
      exact ⟨hj', hj''⟩
    obtain ⟨c, hc⟩ := periodic_values hy u f
    refine ⟨c - a, ?_⟩
    filter_upwards [ha, hc] with i h₁ h₂
    rw [← h₂, ← h₁, map_add, add_sub_cancel_left]
  exact periodic_values hx u f

/-- Adjust by a single integral Frobenius power on the entire field.
This automorphism commutes with every field automorphism. -/
theorem align [PerfectRing A p] (x a : A) :
    ∃ w : A ≃+* A, (Related p x a → w x = a) ∧
      ∀ (g : A ≃+* A) (z : A), w (g z) = g (w z) := by
  by_cases h : Related p x a
  · obtain ⟨i, j, he⟩ := h
    let e := iterateFrobeniusEquiv A p i
    let d := iterateFrobeniusEquiv A p j
    refine ⟨e.trans d.symm, fun _ ↦ d.symm_apply_eq.mpr he, fun g z ↦ ?_⟩
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
    have hd (x : A) : d (g x) = g (d x) := (map_pow g x (p ^ j)).symm
    rw [hd, d.apply_symm_apply]
    exact (map_pow g z (p ^ i)).symm
  exact ⟨RingEquiv.refl A, fun h' ↦ (h h').elim, fun _ _ ↦ rfl⟩

end Nyll.NeukirchUchida.Positive
