/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.GenericFamily
public import Nyll.NeukirchUchida.Horizontal.LimitRelation
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Algebraic specializations through an arbitrary algebraic extension -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField

variable {ι K A : Type*} [Field K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]
    {U : ι → ValuationSubring A} {l : Filter ι}

private theorem descend_algebraic_constant {C R : Type*} [Field C] [Field R] [Algebra C R]
    {a : R} (h : IsAlgebraic (algebraicClosure C R) a) : IsAlgebraic C a :=
  h.restrictScalars C

/-- Algebraicity of the specialized coefficients extends to
each element of any algebraic extension, even in the presence
of inseparability. The target and coefficient fields may vary. -/
theorem algebraic_specialization {R : ι → Type*} [∀ i, Field (R i)]
    (D : ι → Type*) [∀ i, Field (D i)] [∀ i, Algebra (D i) (R i)]
    (j : ∀ i, ResidueField (U i) →+* R i) (hg : GenericFamily l U)
    (h : ∀ t : K, ∀ᶠ i in l, ∃ ht : algebraMap K A t ∈ U i,
      IsAlgebraic (D i) (j i (residue (U i) ⟨algebraMap K A t, ht⟩))) (x : A) :
    ∀ᶠ i in l, ∃ hx : x ∈ U i, IsAlgebraic (D i) (j i (residue (U i) ⟨x, hx⟩)) := by
  obtain ⟨n, a, ⟨m, hm⟩, ha⟩ := finite_relation.mp (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  have hc := eventually_all.mpr (fun k ↦ h (a k))
  have hne : algebraMap K A (a m) ≠ 0 := (map_ne_zero_iff _ (algebraMap K A).injective).mpr hm
  have hu := hg.units (Units.mk0 _ hne)
  filter_upwards [hg x, hc, hu] with i hi hc hu
  let E := algebraicClosure (D i) (R i)
  choose ht hb using hc
  let b (k) : U i := ⟨algebraMap K A (a k), ht k⟩
  let r := (j i).comp (residue (U i))
  let c (k) : E := ⟨r (b k), mem_algebraicClosure_iff.mpr (hb k)⟩
  let y : U i := ⟨x, hi⟩
  have hsum : ∑ k, b k * y ^ k.val = 0 := by
    apply (show Function.Injective (U i).subtype from Subtype.val_injective)
    simp only [map_sum, map_mul, map_pow, map_zero]
    exact ha
  have he : IsAlgebraic E (r y) := by
    refine finite_relation.mpr ⟨n, c, ⟨m, ?_⟩, ?_⟩
    · apply mt (congrArg Subtype.val)
      change j i (residue (U i) (b m)) ≠ 0
      apply (map_ne_zero _).mpr
      apply (residue_ne_zero_iff_isUnit _).mpr
      apply ((U i).valuation_eq_one_iff _).mpr
      exact ((U i).mem_unitGroup_iff _).mp hu
    have he := congrArg r hsum
    simp only [map_sum, map_mul, map_pow, map_zero] at he
    exact he
  exact ⟨hi, descend_algebraic_constant he⟩

end Nyll.NeukirchUchida.Horizontal
