/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MovingAperiodicity
public import Mathlib.Algebra.Ring.Aut

/-! # Geometric stabilizers in the periodic residue case -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField
open Horizontal (GenericFamily)

variable {A B K : Type*} [Field A] [Field B] [Field K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra (ZMod p) K]
    [IsAlgClosed A] [Algebra K A] [Algebra.IsAlgebraic K A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- A transcendental lift forces nonrepeating Frobenius powers
on the opposite side. The residue embeddings may vary independently. -/
theorem aperiodic_of_moving_lift {l : Ultrafilter I}
    {U : I → ValuationSubring A} {W : I → ValuationSubring B}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (f : ∀ i, ResidueField (W i) →+* ResidueField (U i))
    {b : B} {a : A}
    (he : ∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : a ∈ U i,
      residue (U i) ⟨a, ha⟩ = f i (residue (W i) ⟨b, hb⟩))
    (ha : a ∉ C) :
    ∀ᶠ i in l, AperiodicResidue p (W i) b := by
  filter_upwards [he, aperiodic_moving_slices hl hg hd hx h ha] with i hi hi'
  obtain ⟨hb, h', hr⟩ := hi
  obtain ⟨_, ht⟩ := hi'
  rw [hr] at ht
  refine ⟨hb, fun m n hm ↦ ht ?_⟩
  exact (map_pow _ _ _).symm.trans ((congrArg (f i) hm).trans (map_pow _ _ _))

/-- A function whose matched residues fail to be generically
aperiodic lifts to an algebraic constant. -/
theorem algebraic_of_periodic_moving_lift {l : Ultrafilter I}
    {U : I → ValuationSubring A} {W : I → ValuationSubring B}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (f : ∀ i, ResidueField (W i) →+* ResidueField (U i))
    {b : B} {a : A}
    (he : ∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : a ∈ U i,
      residue (U i) ⟨a, ha⟩ = f i (residue (W i) ⟨b, hb⟩))
    (hn : ¬ (∀ᶠ i in l, AperiodicResidue p (W i) b)) : IsAlgebraic (ZMod p) a := by
  apply mem_algebraicClosure_iff.mp
  by_contra ha
  exact hn (aperiodic_of_moving_lift hl hg hd hx h f he ha)

/-- The geometric conjugate bound in the periodic case is one,
independent of the chosen model or rational projection. -/
theorem fixed_of_periodic_moving_lift {l : Ultrafilter I}
    {U : I → ValuationSubring A} {W : I → ValuationSubring B}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (f : ∀ i, ResidueField (W i) →+* ResidueField (U i))
    {b : B} {a : A}
    (he : ∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : a ∈ U i,
      residue (U i) ⟨a, ha⟩ = f i (residue (W i) ⟨b, hb⟩))
    (hn : ¬ (∀ᶠ i in l, AperiodicResidue p (W i) b))
    (g : RingAut A) (hc : ∀ z : C, g z = z) : g a = a :=
  hc ⟨a, mem_algebraicClosure_iff.mpr (algebraic_of_periodic_moving_lift hl hg hd hx h f he hn)⟩

end Nyll.NeukirchUchida.Positive
