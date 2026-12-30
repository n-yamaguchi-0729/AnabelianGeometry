/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Power.Ratios
public import Nyll.GaloisCohomology.FieldTheory.PerfectionLevel
public import Mathlib.Data.Fintype.Option

/-! # Uniform power ratio bounds after passage to the perfection -/

public section

universe u

open AlgebraicCurve IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

variable {k : Type u} {ι R Ω : Type*} [Fintype ι] [Field k] [Field R] [Field Ω]
    [Algebra k R] [Algebra k Ω] [Algebra R Ω] [IsScalarTower k R Ω]

/-- Both the transcendental parameter and the radical witnesses may
lie in the perfection. A single Frobenius iterate descends all of them
while preserving distinctness of the translates. -/
theorem power_ratios_perfection (n : ℕ) (hn : 1 < n) (hc : (n : k) ≠ 0)
    {z : R} (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R]
    {t : Ω} (ht : t ∈ perfectClosure R Ω) (hs : Transcendental k t)
    {a : ι → k} (ha : Function.Injective a) {b : k} (hb : ∀ i, a i ≠ b)
    (h : ∀ i, ∃ c : k, c ≠ 0 ∧ ∃ y ∈ perfectClosure R Ω,
      y ^ n = algebraMap k Ω c / ((t - algebraMap k Ω (a i)) / (t - algebraMap k Ω b))) :
    Fintype.card ι ≤ 3 * n * finrank k⟮z⟯ R := by
  choose c hne y hy he using h
  let p := ringExpChar k
  have : ExpChar R p := expChar_of_injective_algebraMap (algebraMap k R).injective p
  have : ExpChar Ω p := expChar_of_injective_algebraMap (algebraMap k Ω).injective p
  let v : Option ι → Ω := fun i ↦ i.elim t y
  have hv : ∀ i, v i ∈ perfectClosure R Ω := by
    rintro (_ | i)
    · exact ht
    exact hy i
  obtain ⟨m, hm⟩ := FieldTheory.exists_frobenius_level p hv
  let f := iterateFrobenius k p m
  let g := iterateFrobenius Ω p m
  obtain ⟨s, hs'⟩ : ∃ s : R, algebraMap R Ω s = g t := hm none
  have htr : Transcendental k s := by
    intro h
    apply hs
    apply IsAlgebraic.of_pow (expChar_pow_pos k p m)
    change IsAlgebraic k (g t)
    rw [← hs']
    exact (isAlgebraic_algebraMap_iff (algebraMap R Ω).injective).mpr h
  refine power_ratios n hn hc hz htr (f.injective.comp ha)
    (b := f b) (fun i ↦ f.injective.ne (hb i)) ?_
  intro i
  obtain ⟨u, hu⟩ : ∃ u : R, algebraMap R Ω u = g (y i) := hm (some i)
  refine ⟨f (c i), (map_ne_zero f).mpr (hne i), u, (algebraMap R Ω).injective ?_⟩
  have hfg (x : k) : algebraMap k Ω (f x) = g (algebraMap k Ω x) :=
    map_pow (algebraMap k Ω) x (p ^ m)
  rw [map_pow, hu, ← map_pow, he, Function.comp_apply]
  simp only [map_div₀, map_sub, ← IsScalarTower.algebraMap_apply, hfg, hs']

end Nyll.NeukirchUchida.Gonality
