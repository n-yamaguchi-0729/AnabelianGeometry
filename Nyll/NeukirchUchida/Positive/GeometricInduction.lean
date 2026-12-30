/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricBoundDimension
public import Nyll.NeukirchUchida.Positive.Curve.Realization

/-! # Induction for the positive-characteristic Isom correspondence -/

public section

namespace Nyll.NeukirchUchida.Positive

universe u v w z u' v'

variable (p : ℕ) [Fact p.Prime]

/-- The pointed curve theorem supplies the initial dimension, with no
requirement that either finite constant field be algebraically closed. -/
theorem realizationAt_one : RealizationAt.{u, v, w, z} p 1 := by
  intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ hL φ
  rw [Nat.cast_one] at hL
  obtain ⟨e, ⟨-, he⟩, -⟩ := curvePointed_of_trdeg_eq_one (ZMod p) (ZMod p) hL φ
  exact ⟨e, he⟩

/-- It suffices to establish finite families of geometric degree estimates
in dimensions at least two, with realization in one lower dimension.
Conversely the Isom correspondence implies every such estimate. -/
theorem outerMap_bijective_iff_geometric_steps :
    (∀ (K : Type u) (L : Type v) (A : Type w) (B : Type z)
      [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
      [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [CharP K p]
      (k : Type u') (l : Type v') [Field k] [Field l] [Finite k] [Finite l]
      [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L],
      Function.Bijective (outerMap (K := K) (L := L) (A := A) (B := B) p)) ↔
      ∀ d : ℕ, RealizationAt.{u, v, w, z} p (d + 1) →
        GeometricBoundsAt.{u, v, w, z} p (d + 2) := by
  rw [outerMap_bijective_iff_realizationAt, realizationAt_induction_iff,
    and_iff_right (realizationAt_one p)]

end Nyll.NeukirchUchida.Positive
