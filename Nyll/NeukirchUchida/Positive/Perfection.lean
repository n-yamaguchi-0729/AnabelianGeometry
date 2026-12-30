/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Int.GCD
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The fixed field in an algebraic closure in arbitrary characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A]

/-- Automorphisms of an algebraic closure fix the relative perfection pointwise. -/
theorem fixes_perfection (g : Gal(A/K)) (x : perfectClosure K A) : g (x : A) = x := by
  obtain ⟨n, b, hb⟩ := mem_perfectClosure_iff.mp x.property
  have := expChar_of_injective_algebraMap (algebraMap K A).injective (ringExpChar K)
  apply iterateFrobenius_inj A (ringExpChar K) n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← hb, g.commutes]

variable [IsAlgClosure K A]

/-- The absolute Galois group sees the perfection of the ground field. -/
theorem mem_perfection_iff_fixed (x : A) :
    x ∈ perfectClosure K A ↔ ∀ g : Gal(A/K), g x = x := by
  refine ⟨fun hx g ↦ fixes_perfection g ⟨x, hx⟩, fun h ↦ ?_⟩
  let F := perfectClosure K A
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure F A := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).mpr
    (fun g ↦ h (g.restrictScalars K))
  exact ha ▸ (show algebraMap F A a ∈ F from a.property)

/-- A prime-to-characteristic power in the base of a fixed element is already
a power in the base, even when the base is imperfect. -/
theorem power_of_fixed {p n : ℕ} [ExpChar K p] (hn : p.Coprime n)
    {a : K} {x : A} (hx : ∀ g : Gal(A/K), g x = x) (he : x ^ n = algebraMap K A a) :
    ∃ b : K, b ^ n = a := by
  obtain ⟨m, z, hz⟩ := (mem_perfectClosure_iff_pow_mem p).mp
    ((mem_perfection_iff_fixed x).mpr hx)
  apply (pow_mem_range_pow_of_coprime (hn.pow_left m) a).mp
  refine ⟨z, (algebraMap K A).injective ?_⟩
  rw [map_pow, hz, pow_right_comm, he, map_pow]

end Nyll.NeukirchUchida.Positive
