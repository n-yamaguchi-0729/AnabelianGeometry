/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.CommonTorsionPowers
public import Nyll.NeukirchUchida.Positive.Curve.GeometricTorsion
public import Nyll.NeukirchUchida.Horizontal.Constants

/-! # Agreement on all algebraic constants in positive characteristic -/

public section

universe u

open Nyll.NeukirchUchida.Horizontal (Aligned)

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B Ω : Type*} [Field K] [Field L] [Field A] [Field B] [Field Ω]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (c : Type*) [Field c] [Finite c] [Algebra c Ω] [Algebra.IsAlgebraic c Ω]
    (i : Ω →+* A) (j : Ω →+* B) (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include k l c in
/-- Every identification of the algebraic constants is equivariant for the
specified topological isomorphism of absolute Galois groups. The common field
of constants can be any algebraic extension of any finite field. -/
theorem align_constants : Aligned φ i j := by
  intro g x
  have hx : x ∈ separableClosure c Ω :=
    mem_separableClosure_iff.mpr (PerfectField.separable_of_irreducible
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)))
  rcases (mem_constants_iff c x).mp hx with rfl | ⟨n, hn, he⟩
  · exact ⟨0, by rw [map_zero, map_zero], by rw [map_zero, map_zero]⟩
  obtain ⟨q, -, ha, hb⟩ := common_torsion_power k l φ g hn
  exact ⟨x ^ q, (ha _ (by rw [← map_pow, he, map_one])).trans (map_pow i x q).symm,
    (hb _ (by rw [← map_pow, he, map_one])).trans (map_pow j x q).symm⟩

end Nyll.NeukirchUchida.Positive
