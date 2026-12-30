/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RelativePoles
public import Nyll.NeukirchUchida.Positive.Rank.HorizontalDivisor
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer
public import Nyll.NeukirchUchida.Positive.PerfectPoints

/-! # Frobenius conjugacy detected by divisorial residues -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing

variable {K A : Type*} [Field K] [Field A] (k : Type*) [Field k] [Finite k]
    [Algebra k K] [Algebra.EssFiniteType k K] [Algebra K A] [Algebra.IsAlgebraic K A]
    [Algebra k A] [IsScalarTower k K A]

/-- In dimension at least two, knowing the Frobenius orbit of a
function at every place of regularity determines its orbit globally.
Only one direction of the condition on the pole sets is needed.
The exponents in the local tests may be chosen independently. -/
theorem frobenius_iff_divisors (p : ℕ) [NeZero p] (hd : 1 < Algebra.trdeg k K) (x y : A) :
    Related p x y ↔
      ∀ U : ValuationSubring A, IsDivisorial k (U.comap (algebraMap K A)) →
        ∀ hx : x ∈ U, ∃ hy : y ∈ U,
          Related p (residue U ⟨x, hx⟩) (residue U ⟨y, hy⟩) := by
  constructor
  · rintro ⟨i, j, h⟩ U _ hx
    have hy := Horizontal.mem_of_pow_mem U (show y ^ p ^ j ∈ U by
      rw [← h]
      exact U.pow_mem hx _)
    refine ⟨hy, i, j, ?_⟩
    rw [← map_pow, ← map_pow]
    exact congrArg (residue U) (Subtype.ext h)
  intro h
  have ax : IsAlgebraic k⟮x⟯ x := isAlgebraic_algebraMap (A := A) (AdjoinSimple.gen k x)
  have ay : IsAlgebraic k⟮x⟯ y :=
    isAlgebraic_of_poles (K := K) k (fun U hu hx ↦ (h U hu hx).choose)
  obtain ⟨U, hu, hr⟩ := horizontal_divisor k hd x
  have hx := hr x ax
  obtain ⟨hy, i, j, he⟩ := h U hu hx
  have hz : residue U ((⟨x, hx⟩ : U) ^ p ^ i - ⟨y, hy⟩ ^ p ^ j) = 0 := by
    rw [map_sub, map_pow, map_pow, he, sub_self]
  have hn : x ^ p ^ i - y ^ p ^ j ∈ U.nonunits :=
    U.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp hz)
  have hs : IsAlgebraic k⟮x⟯ (x ^ p ^ i - y ^ p ^ j) :=
    ((ax.isIntegral.pow _).sub (ay.isIntegral.pow _)).isAlgebraic
  exact ⟨i, j, sub_eq_zero.mp ((U.mem_nonunits_iff_or.mp hn).resolve_right
    (not_not.mpr (hr _ hs.inv)))⟩

end Nyll.NeukirchUchida.Positive
