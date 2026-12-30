/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MovingOrbit
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Simultaneous lifting and the orbit bound for projected norms -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily)

variable {A K J : Type*} [Field A] [Field K] [Fintype J]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra (ZMod p) K]
    [IsAlgClosed A] [Algebra K A] [Algebra.IsAlgebraic K A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- Projected norm identities on varying subsets of a finite list
of conjugates recover a lift of the designated factor. They bound
its orbit by the full length of the list, even if the active subset
depends on the place. -/
theorem lift_of_projected_products {l : Ultrafilter I} {U : I → ValuationSubring A}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (R : Type*) [Field R] [Algebra R A]
    (s : I → Finset J) (y : ∀ i, J → ResidueField (U i)) (w : Finset C)
    (hw : 2 * Fintype.card J < w.card)
    (hv : ∀ b ∈ w, ∃ (m : ℕ) (u : Rˣ), m ≠ 0 ∧
      ∀ᶠ i in l, ∃ z : U i, (z : A) = algebraMap R A u ∧ IsUnit z ∧ ∃ c : C,
        (∏ r ∈ s i, (y i r - constantReduction (ZMod p) (U i) b)) ^ m =
          residue (U i) z * constantReduction (ZMod p) (U i) c)
    {q : J} (hq : ∀ᶠ i in l, q ∈ s i) (hy : ∀ᶠ i in l, Aperiodic p (y i q)) :
    ∃ a : A, (∀ᶠ i in l, ∃ ha : a ∈ U i, residue (U i) ⟨a, ha⟩ = y i q) ∧
      ∃ S : Set A, S.Finite ∧ S.ncard ≤ Fintype.card J ∧
        ∀ g : RingAut A, (∀ z : C, g z = z) →
          (∀ u : R, g (algebraMap R A u) = algebraMap R A u) → g a ∈ S := by
  classical
  have hs : ∀ᶠ i in l, ∃ T : Finset J, s i = T := Eventually.of_forall fun i ↦ ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.mp hs
  obtain ⟨i, hi, hq⟩ := (hT.and hq).exists
  have hcard := Finset.card_le_univ T
  have ht := (Nat.mul_le_mul_left 2 hcard).trans_lt hw
  let P := fun a ↦ a ∈ Set.range (algebraMap R A)
  have hm (b : C) (hb : b ∈ w) : ∃ m : ℕ, m ≠ 0 ∧ ∃ a : A, P a ∧
      ∀ᶠ i in l, ∃ ha : a ∈ U i, ∃ c : C,
        (∏ r ∈ T, (y i r - constantReduction (ZMod p) (U i) b)) ^ m =
          residue (U i) ⟨a, ha⟩ * constantReduction (ZMod p) (U i) c := by
    obtain ⟨m, u, hn, hu⟩ := hv b hb
    refine ⟨m, hn, _, ⟨(u : R), rfl⟩, ?_⟩
    filter_upwards [hu, hT] with i hi he
    obtain ⟨z, hz, _, c, hc⟩ := hi
    have ha : algebraMap R A (u : R) ∈ U i := hz ▸ z.property
    rw [he, show z = (⟨_, ha⟩ : U i) from Subtype.ext hz] at hc
    exact ⟨ha, c, hc⟩
  obtain ⟨a, ha, S, hS, hn, hf⟩ := specialize_with_orbit_of_moving_products
    hl hg hd hx h P T y w ht hm (hi ▸ hq) hy
  refine ⟨a, ha, S, hS, hn.trans hcard, fun g hc hu ↦ hf g hc ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hu u

end Nyll.NeukirchUchida.Positive
