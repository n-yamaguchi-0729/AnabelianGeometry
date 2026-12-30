/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MovingOrbit
public import Nyll.NeukirchUchida.Positive.Rank.MovingAperiodicity
public import Nyll.NeukirchUchida.Positive.Rank.EventualResidues

/-! # Projection degree bounds from moving products -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField Module
open Horizontal (GenericFamily)

variable {A K M k J R : Type*} [Field A] [Field K] [Field M] [Field k] [Field R]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra k M] [Algebra M A]
    (s : Set M) [Algebra R A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

variable [Algebra (ZMod p) K] [IsAlgClosed A] [Algebra K A] [Algebra.IsAlgebraic K A]

/-- Apply mixed product interpolation at the rational projection
of a finite model. The designated factor is prescribed only as a
residue germ and the permissible multipliers may involve arbitrary
algebraic constants. -/
theorem geometric_bound_of_moving_products {l : Ultrafilter I} {U : I → ValuationSubring A}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (hR : ∀ g : RingAut A, (∀ z : C, g z = z) →
      (∀ x ∈ s, g (algebraMap M A x) = algebraMap M A x) →
      ∀ u : R, g (algebraMap R A u) = algebraMap R A u)
    (T : Finset J) (y : ∀ i, J → ResidueField (U i)) (w : Finset C)
    (hT : T.card ≤ finrank (adjoin k s) M) (hw : 2 * T.card < w.card)
    (hv : ∀ b ∈ w, ∃ n : ℕ, n ≠ 0 ∧ ∃ u : R,
      ∀ᶠ i in l, ∃ ha : algebraMap R A u ∈ U i, ∃ c : C,
        (∏ q ∈ T, (y i q - constantReduction (ZMod p) (U i) b)) ^ n =
          residue (U i) ⟨algebraMap R A u, ha⟩ * constantReduction (ZMod p) (U i) c)
    {q : J} (hq : q ∈ T) {a : A}
    (ha : ∀ᶠ i in l, ∃ h : a ∈ U i, residue (U i) ⟨a, h⟩ = y i q) :
    ∃ S : Set A, S.Finite ∧ S.ncard ≤ finrank (adjoin k s) M ∧
      ∀ g : RingAut A, (∀ z : C, g z = z) →
        (∀ z ∈ s, g (algebraMap M A z) = algebraMap M A z) → g a ∈ S := by
  by_cases hc : a ∈ C
  · refine ⟨{a}, Set.finite_singleton _, ?_, fun g hg _ ↦ hg ⟨a, hc⟩⟩
    rw [Set.ncard_singleton]
    exact (Finset.card_pos.mpr ⟨q, hq⟩).trans_le hT
  have hy : ∀ᶠ i in l, Aperiodic p (y i q) := by
    filter_upwards [ha, aperiodic_moving_slices hl hg hd hx h hc] with i hi h'
    obtain ⟨_, he⟩ := hi
    obtain ⟨_, hp⟩ := h'
    rwa [← he]
  obtain ⟨v, hv', S, hS, hn, hfix⟩ := specialize_with_orbit_of_moving_products
    hl hg hd hx h (fun a ↦ a ∈ Set.range (algebraMap R A)) T y w hw (fun b hb ↦ by
      obtain ⟨n, hn, u, hu⟩ := hv b hb
      exact ⟨n, hn, _, ⟨u, rfl⟩, hu⟩) hq hy
  have he : a = v := by
    apply eq_of_eventual_reductions (hg.mono hl)
    filter_upwards [ha, hv'] with i hi hi'
    obtain ⟨u, hu⟩ := hi
    obtain ⟨v, hv⟩ := hi'
    exact ⟨u, v, hu.trans hv.symm⟩
  rw [he]
  refine ⟨S, hS, hn.trans hT, fun g hc hs ↦ hfix g hc ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hR g hc hs u

end Nyll.NeukirchUchida.Positive
