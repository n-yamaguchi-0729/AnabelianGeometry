/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorAction
public import Nyll.NeukirchUchida.Horizontal.DegreeBounds
public import Nyll.NeukirchUchida.Horizontal.Alignment

/-! # From matching residue fields to the prescribed Galois action -/

public section

namespace Nyll.NeukirchUchida.Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    [Algebra.EssFiniteType ℚ K] {d : ℕ}

/-- Agreement of the actions follows already from the inclusions on
fixed fields, without assuming their reverses. -/
theorem PreservesLevels.realizes {e : B ≃+* A} (he : PreservesLevels φ e)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) (g : Gal(A/K)) (b : B) :
    φ g b = e.symm (g (e b)) := by
  obtain ⟨θ, hi, h, hθ⟩ := he.action
  have ht := hθ g b
  rwa [eq_of_preserves_open hd hi h] at ht

/-- Divisor matches provide both the simultaneous specializations and
the finite-rank norm systems. Interpolating the latter in the former
recovers one field isomorphism at all finite levels. -/
theorem MatchesDivisors.realization [Algebra.EssFiniteType ℚ L] (hm : MatchesDivisors φ d)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) (hd' : Algebra.trdeg ℚ L = ↑(d + 1)) :
    ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)) := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  let j := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] B).toRingHom
  obtain ⟨i, h⟩ := exists_aligned j φ
  have hpos : Algebra.trdeg ℚ K ≠ 0 := hd.trans_ne (Nat.cast_ne_zero.mpr d.succ_ne_zero)
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.mp hpos).transcendental
  obtain ⟨u, hu⟩ := (hm.hasConjugateSlices hd hd').generic
    ((transcendental_algebraMap_iff (algebraMap K A).injective).mpr ht)
  obtain ⟨e, he⟩ := preservesLevels_of_bounds (φ := φ) (hu.source i) (hu.target j) hd hd'
    (fun H ↦ hu.degreeBounds H h hm hd hd')
  exact ⟨e, he.realizes hd⟩

end Nyll.NeukirchUchida.Horizontal
