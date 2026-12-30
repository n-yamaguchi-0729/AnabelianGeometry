/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProjectiveFactors
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Conjugates detected by fixed powers of translated products -/

public section

namespace AlgebraicCurve

open IntermediateField

variable {E X R ι : Type*} [Field E] [Field X] [Algebra E X] [IsAlgClosed E]

private theorem scalar_of_equal_powers {u v : X} {d : ℕ} (hd : d ≠ 0)
    (h : u ^ d = v ^ d) : ∃ c : E, u = c • v := by
  by_cases hv : v = 0
  · rw [hv, zero_pow hd] at h
    exact ⟨0, (eq_zero_of_pow_eq_zero h).trans (zero_smul E v).symm⟩
  have ha : IsAlgebraic E (u / v) := by
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hd)
    rw [div_pow, h, div_self (pow_ne_zero _ hv)]
    exact isAlgebraic_one
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure E X)] at hm
  obtain ⟨c, he⟩ := mem_bot.mp hm
  exact ⟨c, by rw [Algebra.smul_def, he, div_mul_cancel₀ _ hv]⟩

/-- If an automorphism fixes a positive power of every sampled
product, it sends each nonconstant factor to a factor of the
same product. The sampling takes place in an algebra that may
be a proper subring of the ambient field. -/
theorem conjugate_of_product_powers [CommRing R] [Algebra E R]
    (f : R →ₐ[E] X) (hf : Function.Injective f) (g : R ≃ₐ[E] R)
    (s : Finset ι) (z : ι → R) (t : Finset E) (ht : 2 * s.card < t.card)
    (h : ∀ c ∈ t, ∃ d : ℕ, d ≠ 0 ∧
      g ((∏ r ∈ s, (z r - algebraMap E R c)) ^ d) =
        (∏ r ∈ s, (z r - algebraMap E R c)) ^ d)
    {q : ι} (hq : q ∈ s) (hz : f (z q) ∉ Set.range (algebraMap E X)) :
    ∃ r ∈ s, g (z q) = z r := by
  have hn : Transcendental E (f (g (z q))) := by
    intro ha
    have hm := mem_algebraicClosure_iff.mpr ha
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure E X)] at hm
    obtain ⟨c, he⟩ := mem_bot.mp hm
    have he' : algebraMap E R c = z q := g.injective (hf (by
      rw [g.commutes, f.commutes]
      exact he))
    exact hz ⟨c, by rw [← he', f.commutes]⟩
  have hv (c : E) (hc : c ∈ t) : ∃ u : E, (∏ r ∈ s, (f (g (z r)) - algebraMap E X c)) =
      u • (∏ r ∈ s, (f (z r) - algebraMap E X c)) := by
    obtain ⟨d, hd, he⟩ := h c hc
    apply scalar_of_equal_powers hd
    simpa only [map_pow, map_prod, map_sub, g.commutes, f.commutes] using congrArg f he
  obtain ⟨r, hr, he⟩ := factor_of_projective_values s (fun r ↦ f (z r))
    (fun r ↦ f (g (z r))) t ht hv hq hn
  exact ⟨r, hr, hf he⟩

end AlgebraicCurve
