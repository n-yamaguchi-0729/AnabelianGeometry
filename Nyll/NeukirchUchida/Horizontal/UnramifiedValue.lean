/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaTests
import Nyll.NeukirchUchida.Horizontal.ResidueKummer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Trace.Basic

/-! # Values of radicals in finite Galois extensions with trivial inertia -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing

variable (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] [IsGalois K E]
    (U : ValuationSubring E)

local notation "R" => integralConjugates K U
local notation "r" => reduceConjugates K U

private theorem exists_nonzero_reduced_sum [FiniteDimensional K E]
    (hi : ∀ t ∈ U.inertiaSubgroup K, t.val = 1)
    (w : Gal(E/K) → ResidueField U) (hw : w 1 ≠ 0) :
    ∃ c : R, ∑ g : Gal(E/K), w g * r (g • c) ≠ 0 := by
  let f (g : Gal(E/K)) : R →* ResidueField U :=
    ((r).comp (MulSemiringAction.toRingHom Gal(E/K) R g)).toMonoidHom
  have hf : Function.Injective f := by
    intro g h he
    have hfix (a : R) : r ((g * h⁻¹) • a) = r a := by
      have he' : r (g • (h⁻¹ • a)) = r (h • (h⁻¹ • a)) :=
        DFunLike.congr_fun he (h⁻¹ • a)
      rw [mul_smul, he', smul_inv_smul]
    obtain ⟨t, ht, ht'⟩ := inertia_of_preserves_reduction K U (g * h⁻¹) hfix
    exact mul_inv_eq_one.mp (ht.symm.trans (hi t ht'))
  have hl := (linearIndependent_monoidHom R (ResidueField U)).comp f hf
  by_contra! h
  have hz : ∑ g : Gal(E/K), w g • (f g : R → ResidueField U) = 0 := by
    funext a
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h a
  exact hw (linearIndependent_iff'.mp hl Finset.univ w hz 1 (Finset.mem_univ _))

/-- With trivial inertia the reductions of distinct automorphisms are distinct
characters. A weighted trace then gives a base representative of the value of a
radical. The residue characteristic may divide the degree of the extension. -/
theorem exists_base_value_of_trivial_inertia [FiniteDimensional K E]
    (hi : ∀ t ∈ U.inertiaSubgroup K, t.val = 1)
    {x : E} (hx : x ≠ 0) {n : ℕ} [NeZero n] (hp : ∀ g : Gal(E/K), (g x) ^ n = x ^ n) :
    ∃ a : K, U.valuation (algebraMap K E a / x) = 1 := by
  let z (g : Gal(E/K)) : U := ⟨g x / x, mem_of_pow_mem U (n := n) (by
    rw [div_pow, hp, div_self (pow_ne_zero n hx)]
    exact U.one_mem)⟩
  have hz : z 1 = 1 := Subtype.ext (div_self hx)
  obtain ⟨c, hc⟩ := exists_nonzero_reduced_sum K U hi (fun g ↦ residue U (z g))
    (by rw [hz, map_one]; exact one_ne_zero)
  let w := ∑ g : Gal(E/K), z g * atPlace K U (g • c)
  have hw : residue U w ≠ 0 := by
    unfold w
    simp only [map_sum, map_mul]
    exact hc
  refine ⟨Algebra.trace K E (x * (c : E)), ?_⟩
  have he : U.subtype w = algebraMap K E (Algebra.trace K E (x * (c : E))) / x := by
    unfold w
    rw [trace_eq_sum_automorphisms, map_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    rw [map_mul, map_mul]
    exact div_mul_eq_mul_div (g x) x (g (c : E))
  rw [← he]
  exact (U.valuation_eq_one_iff w).mp ((residue_ne_zero_iff_isUnit _).mp hw)

end Nyll.NeukirchUchida.Horizontal
