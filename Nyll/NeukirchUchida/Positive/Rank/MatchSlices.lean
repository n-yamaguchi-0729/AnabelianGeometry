/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorCriterion
public import Nyll.NeukirchUchida.Positive.Rank.DivisorSlices
public import Nyll.NeukirchUchida.Positive.Rank.PoleExclusion

/-! # Cofinal simultaneous specializations of matched divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter
open Horizontal (GenericFamily)

universe u v w z

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) A]
    [Algebra.EssFiniteType (ZMod p) K] [Algebra.EssFiniteType (ZMod p) L]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K] [Infinite L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ih : RealizationAt.{u, v, w, z} p d)
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 1)) (hL : Algebra.trdeg (ZMod p) L = ↑(d + 1))

include ih hK hL

/-- Match all conjugates of the same family at every algebraic
constant. Each fixed function on either side is integral away
from a finite exceptional set, for each change of coordinates. -/
theorem match_slices {t : A} (ht : Transcendental (ZMod p) t) :
    ∃ (U : algebraicClosure (ZMod p) A → ValuationSubring A)
      (P : ∀ (g : RingAut A) c, DivisorMatch φ ((U c).comap g.toRingHom) p d),
      (∀ c, t - (c : A) ∈ (U c).nonunits) ∧ GenericFamily cofinite U ∧
        ∀ g, GenericFamily cofinite (fun c ↦ (P g c).W) := by
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have ha := lift_trdeg_add_eq (ZMod p) K A
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, hK, Cardinal.lift_natCast] at ha
  have hd : Algebra.trdeg (ZMod p) A = ↑(d + 1) := Cardinal.lift_eq_natCast_iff.mp ha.symm
  obtain ⟨U, x, hg, hu⟩ := divisor_slices hd ht
  have hm (g : RingAut A) (c) := match_divisor φ ih hK hL
    (((hu c).2.1.conjugate g).divisor (conjugate_proper (hu c).1 g) hK)
  let P := fun g c ↦ Classical.choice (hm g c)
  refine ⟨U, P, fun c ↦ (hu c).2.2, hg, fun g ↦ ?_⟩
  exact genericFamily_matched (P g) (hg.comap g.toRingHom)
    (Eventually.of_forall fun c ↦ (hu c).2.1.conjugate g)

/-- Given finite integrality tests and finitely many automorphisms,
all but finitely many prescribed values have a common specialization
meeting these tests. -/
theorem simultaneous_slices {t : A} (ht : Transcendental (ZMod p) t)
    {s : Set A} (hs : s.Finite) {b : Set B} (hb : b.Finite)
    {T : Set (RingAut A)} (hT : T.Finite) :
    ∀ᶠ c : algebraicClosure (ZMod p) A in cofinite, ∃ U : ValuationSubring A,
      t - (c : A) ∈ U.nonunits ∧ s ⊆ U ∧
        ∀ g ∈ T, ∃ P : DivisorMatch φ (U.comap g.toRingHom) p d, b ⊆ P.W := by
  obtain ⟨U, P, hx, hg, hw⟩ := match_slices φ ih hK hL ht
  have ha : ∀ᶠ c in cofinite, s ⊆ U c := (eventually_all_finite hs).mpr fun y _ ↦ hg y
  have h : ∀ᶠ c in cofinite, ∀ g ∈ T, b ⊆ (P g c).W := (eventually_all_finite hT).mpr
    fun g _ ↦ (eventually_all_finite hb).mpr fun y _ ↦ hw g y
  filter_upwards [ha, h] with c hc h'
  exact ⟨U c, hx c, hc, fun g hg ↦ ⟨P g c, h' g hg⟩⟩

end Nyll.NeukirchUchida.Positive
