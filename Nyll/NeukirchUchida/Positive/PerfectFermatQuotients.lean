/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.FermatQuotients
public import Nyll.NeukirchUchida.Positive.Perfection

/-! # Power tests for ratios on perfected geometric fields -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

variable (k : Type u) {F E A : Type*} [Field k] [PerfectField k] [Field F] [Field E] [Field A]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E] [Algebra.IsAlgebraic F E]
    [Algebra.EssFiniteType (algebraicClosure k E) E] [Algebra E A] [IsAlgClosure E A]
    [Algebra k A] [Algebra F A] [IsScalarTower k E A]

/-- One power test for the conjugate quotient of a Fermat coordinate
still suffices after passage to the perfection. The radical can itself
lie in the perfection. -/
theorem Fermat.perfect_conjugate_bound (p : ℕ) [hp : Fact p.Prime] [CharP E p] :
    ∃ M : ℕ, ∀ x ∈ perfectClosure E A, ∀ y ∈ perfectClosure E A,
      x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) = 1 →
      ∀ (g : Gal(A/F)) (σ : Gal(E/F)), (∀ a : E, algebraMap E A (σ a) = g (algebraMap E A a)) →
      ∀ n : ℕ, p.Coprime n → M < n →
        ∀ w ∈ perfectClosure E A, w ^ n = g x / x → IsAlgebraic k (g x / x) := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap E A).injective p
  obtain ⟨M, hM⟩ := conjugate_bound (E := E) k F p
  refine ⟨M, fun x hx y hy he g σ hg n hn hmn w hw hw' ↦ ?_⟩
  obtain ⟨i, u, hu⟩ := (mem_perfectClosure_iff_pow_mem p).mp hx
  obtain ⟨j, v, hv⟩ := (mem_perfectClosure_iff_pow_mem p).mp hy
  let a := u ^ p ^ j
  have ha : algebraMap E A a = x ^ p ^ (i + j) := by
    rw [show a = u ^ p ^ j from rfl, map_pow, hu, pow_add, pow_mul]
  have hb : algebraMap E A (v ^ p ^ i) = y ^ p ^ (i + j) := by
    rw [map_pow, hv, add_comm i j, pow_add, pow_mul]
  have hm : a ^ (p ^ 2 + 1) + (v ^ p ^ i) ^ (p ^ 2 + 1) = 1 := by
    apply (algebraMap E A).injective
    rw [map_add, map_pow, ha, map_pow, hb, map_one]
    simpa only [map_add, map_pow, map_one, iterateFrobenius_def] using
      congrArg (iterateFrobenius A p (i + j)) he
  have hr : algebraMap E A (σ a / a) = (g x / x) ^ p ^ (i + j) := by
    rw [map_div₀, hg, ha, map_pow, div_pow]
  apply IsAlgebraic.of_pow (pow_pos hp.out.pos (i + j))
  rw [← hr]
  apply (isAlgebraic_algebraMap_iff (algebraMap E A).injective).mpr
  apply hM _ _ hm σ n hn hmn
  apply power_of_fixed (x := w ^ p ^ (i + j)) hn
  · intro t
    rw [map_pow, (mem_perfection_iff_fixed w).mp hw t]
  rw [pow_right_comm, hw', hr]

end Nyll.NeukirchUchida.Positive
