/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Witness
public import Nyll.NeukirchUchida.Positive.Rank.RadicalCharacters

/-! # Prime radicals and inertia at a valuation in characteristic p -/

public section

namespace Nyll.NeukirchUchida.Positive

open HilbertRamification.ValuationSubring Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {p ℓ : ℕ} [NeZero ℓ]

/-- Inertia fixes every unit whose power is fixed in positive
characteristic. Reduction is injective on the roots of unity. -/
theorem inertia_fixed_unit [Fact p.Prime] [CharP A p] {z : A} (hz : U.valuation z = 1)
    (g : U.decompositionSubgroup K) (hg : g ∈ U.inertiaSubgroup K)
    (he : g.val (z ^ ℓ) = z ^ ℓ) : g.val z = z := by
  let _ : Algebra (ZMod p) A := ZMod.algebra _ _
  have : U.valuation.IsTrivialOn (ZMod p) := by
    apply Valuation.IsTrivialOn.of_le_one
    intro a
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    exact (U.valuation_le_one_iff _).mpr (natCast_mem U _)
  have hz' : z ≠ 0 := U.valuation.ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have h : (g.val z / z) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hz')]
  have ha : IsAlgebraic (ZMod p) (g.val z / z) :=
    IsAlgebraic.of_pow (NeZero.pos ℓ) (h.symm ▸ isAlgebraic_one)
  have hs := (mem_inertiaGroup_iff_sub_mem_nonunits U g).mp hg
    ⟨z, (U.valuation_le_one_iff _).mp hz.le⟩
  have hu : U.valuation (g.val z / z - 1) < 1 := by
    rw [div_sub_one hz', map_div₀, hz, div_one]
    exact U.mem_nonunits_iff.mp hs
  apply (div_eq_one_iff_eq hz').mp
  by_contra hn
  exact Valuation.transcendental_of_ne_one (ZMod p) _ (sub_ne_zero.mpr hn) hu.ne
    (ha.sub isAlgebraic_one)

section Orbit

universe u

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [IsAlgClosure F E]
    {V : ValuationSubring E} [Fact ℓ.Prime] [NeZero (ℓ : F)]

/-- If a value is not divisible by ℓ, every ℓ-th root of a representative
is moved by a pro-ℓ element of inertia. This applies to valuations of
arbitrary rank. -/
theorem primary_moves_radical {ζ : F} (hζ : IsPrimitiveRoot ζ ℓ)
    {a : F} (ha : ∀ b : F, V.valuation (algebraMap F E (b ^ ℓ)) ≠
      V.valuation (algebraMap F E a)) {x : E} (hx : x ^ ℓ = algebraMap F E a) :
    ∃ t ∈ V.inertiaSubgroup F, IsPElement ℓ t.val ∧ t.val x ≠ x := by
  obtain ⟨g, hi, y, hy, hm, he⟩ := inertia_prime_orbit_root hζ ha
  obtain ⟨t, ht, hp, hn⟩ := primary_of_orbit g hi hm he
  have hy₀ : y ≠ 0 := fun h ↦ hn (by rw [h, map_zero])
  have hv : (x / y) ^ ℓ = 1 := by
    rw [div_pow, hx, ← hy, div_self (pow_ne_zero _ hy₀)]
  have hf := (fixed_coordinates (A := E) hζ).2 t.val _ hv
  have hxy : x / y * y = x := div_mul_cancel₀ _ hy₀
  refine ⟨t, ht, hp, fun h ↦ hn ?_⟩
  have hs : x / y ≠ 0 := by
    intro e
    rw [e, zero_pow (NeZero.ne ℓ)] at hv
    exact zero_ne_one hv
  apply mul_left_cancel₀ hs
  calc
    x / y * t.val y = t.val (x / y * y) := by rw [map_mul, hf]
    _ = x / y * y := by rw [hxy, h]

end Orbit

end Nyll.NeukirchUchida.Positive
