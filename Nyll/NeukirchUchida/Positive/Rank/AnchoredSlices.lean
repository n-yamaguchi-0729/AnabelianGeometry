/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GenericAnchor
public import Nyll.NeukirchUchida.Positive.Rank.SliceGonality
public import Nyll.NeukirchUchida.Positive.Rank.MovingSlices
public import Nyll.NeukirchUchida.Positive.Rank.DivisorCriterion

/-! # Matching sheared slices with a nonconstant residue -/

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
    {t : K} {x : Fin (d + 1) → K}

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- Every ultrafilter on which both sides of a family of sheared
slices are generic has a fixed function with nonconstant reduction
on the matched side. -/
theorem anchor_of_shears {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ))
    (h : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    {U : I → ValuationSubring A} (P : ∀ i, DivisorMatch φ (U i) p (d + 1))
    {l : Ultrafilter I} (hu : GenericFamily l U)
    (hw : GenericFamily l (fun i ↦ (P i).W))
    (hx : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits) :
    ∃ b : B, ∀ᶠ i in l, AperiodicResidue p (P i).W b := by
  obtain ⟨F, m, hF⟩ := sheared_gonality (A := A) hd h
  exact exists_aperiodic_matched (m := m) (fun i : I ↦ F i.1) P hd hu hw
    (Eventually.of_forall fun i ↦ (hx i).1)
    (Eventually.of_forall fun i ↦ hF i.1 i.2 _ (P i).left (hx i).2)

/-- Match all changes of coordinates along one family. The two
genericity statements hold on the iterated filter. Every refining
ultrafilter also supplies a nonconstant function on the right. -/
theorem anchored_slices (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (ih : RealizationAt.{u, v, w, z} p (d + 1))
    (hK : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ))
    (hL : Algebra.trdeg (ZMod p) L = ↑(d + 2 : ℕ))
    (h : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K)) :
    ∃ (U : I → ValuationSubring A)
      (P : ∀ (g : RingAut A) i, DivisorMatch φ ((U i).comap g.toRingHom) p (d + 1)),
      (∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
        algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits) ∧
      GenericFamily ((atTop : Filter ℕ).curry cofinite) U ∧
      (∀ g, GenericFamily ((atTop : Filter ℕ).curry cofinite) (fun i ↦ (P g i).W)) ∧
      ∀ l : Ultrafilter I, l.toFilter ≤ (atTop : Filter ℕ).curry cofinite →
        ∃ b : B, ∀ᶠ i in l, AperiodicResidue p (P 1 i).W b := by
  obtain ⟨U, hu, hx⟩ := moving_slices (A := A) hK h
  have hm (g : RingAut A) (i : I) := match_divisor φ ih hK hL
    (((hx i).2.1.conjugate g).divisor (conjugate_proper (hx i).1 g) hK)
  let P := fun g i ↦ Classical.choice (hm g i)
  have hw (g : RingAut A) :
      GenericFamily ((atTop : Filter ℕ).curry cofinite) (fun i ↦ (P g i).W) :=
    genericFamily_matched (P g) (hu.comap g.toRingHom)
      (Eventually.of_forall fun i ↦ (hx i).2.1.conjugate g)
  refine ⟨U, P, fun i ↦ (hx i).2, hu, hw, fun l hl ↦ ?_⟩
  have he : (fun i ↦ (U i).comap (1 : RingAut A).toRingHom) = U :=
    funext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl
  refine anchor_of_shears hK h (P 1) ?_ ((hw 1).mono hl) ?_
  · rw [he]
    exact hu.mono hl
  intro i
  rw [show (U i).comap (1 : RingAut A).toRingHom = U i from congrFun he i]
  exact (hx i).2

end Nyll.NeukirchUchida.Positive
