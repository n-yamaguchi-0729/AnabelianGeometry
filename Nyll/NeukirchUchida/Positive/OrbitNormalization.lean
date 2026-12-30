/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusWeights
public import Mathlib.FieldTheory.Perfect

/-! # Frobenius shifts chosen before a finite family of norm factors -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open GaloisCohomology

private theorem extend_shift {p i j m : ℕ} (h : i ≤ m)
    {T : Type*} [Field T] {x y : T} (hx : x ^ p ^ i = y ^ p ^ j) :
    x ^ p ^ m = y ^ p ^ (j + (m - i)) := by
  rw [pow_add, pow_mul, ← hx, ← pow_mul, ← pow_add, Nat.add_sub_of_le h]

variable {Ω : Type*} [Field Ω] (p : ℕ) (ρ e : Ω ≃+* Ω)

/-- Choose the two powers, using zero off the selected orbit. -/
theorem orbit_offsets :
    ∃ m r : ℕ, SameFrobeniusOrbit p ρ e → ∀ x, ρ x ^ p ^ m = e x ^ p ^ r := by
  by_cases h : SameFrobeniusOrbit p ρ e
  · obtain ⟨m, r, hr⟩ := h
    exact ⟨m, r, fun _ ↦ hr⟩
  exact ⟨0, 0, fun hm ↦ (h hm).elim⟩

variable (E : Type*) [Field E] [Fact p.Prime] [CharP E p] [PerfectField E]

/-- The adjustment of one coordinate depends only on the two coefficient
automorphisms. In particular it is the same at every finite level. -/
def orbitAdjustment : E ≃+* E :=
  let h := orbit_offsets p ρ e
  (iterateFrobeniusEquiv E p h.choose_spec.choose).trans
    (iterateFrobeniusEquiv E p h.choose).symm

/-- A single common power clears the negative Frobenius exponents of the
preselected adjustments, without changing the adjusted coordinates. -/
theorem simultaneous_adjustments {I : Type*} [Finite I] (g : I → Ω ≃+* Ω) :
    ∃ (m : ℕ) (r : I → ℕ),
      (∀ i, SameFrobeniusOrbit p (g i) e → ∀ x, g i x ^ p ^ m = e x ^ p ^ r i) ∧
      ∀ i (z : E), orbitAdjustment p (g i) e E z ^ p ^ m = z ^ p ^ r i := by
  let _ := Fintype.ofFinite I
  let h (i : I) := orbit_offsets p (g i) e
  let a (i : I) := (h i).choose
  let b (i : I) := (h i).choose_spec.choose
  let m := Finset.univ.sup a
  have hm (i : I) : a i ≤ m := Finset.le_sup (f := a) (Finset.mem_univ i)
  refine ⟨m, fun i ↦ b i + (m - a i), fun i hi x ↦ extend_shift (hm i)
    ((h i).choose_spec.choose_spec hi x), fun i z ↦ extend_shift (hm i) ?_⟩
  exact (iterateFrobeniusEquiv E p (a i)).apply_symm_apply
    (iterateFrobeniusEquiv E p (b i) z)

end Nyll.NeukirchUchida.Positive
