/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ProjectedResidue
public import Nyll.NeukirchUchida.Positive.Rank.ProjectedProducts
public import Nyll.NeukirchUchida.Positive.Rank.PeriodicLift
public import Nyll.NeukirchUchida.Positive.Rank.EventualResidues

/-! # Lifting one projected residue function and bounding its orbit -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily)

variable {A B K : Type*} [Field A] [Field B] [Field K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] [Algebra (ZMod p) K]
    [IsAlgClosed A] [Algebra K A] [Algebra.IsAlgebraic K A]

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- The projected family of a nonconstant residue gives a lift and
a bound on its geometric orbit simultaneously. -/
theorem ProjectedResidue.lift {l : Ultrafilter I}
    {U : I → ValuationSubring A} {W : I → ValuationSubring B}
    (hl : l.toFilter ≤ (atTop : Filter ℕ).curry cofinite)
    (hg : GenericFamily ((atTop : Filter ℕ).curry cofinite) U)
    {x : Fin (d + 1) → K} {t : K}
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2))
    (hx : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K))
    (h : ∀ i : I, IndependentAt p (U i) (algebraMap K A ∘ x) ∧
      algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits)
    (f : ∀ i, ResidueField (W i) →+* ResidueField (U i))
    {b : B} {n : ℕ} {G : RingAut A → Prop}
    (hp : ProjectedResidue p l U W f b n G) (hb : ∀ᶠ i in l, AperiodicResidue p (W i) b) :
    ∃ a : A, (∀ᶠ i in l, ∃ hb : b ∈ W i, ∃ ha : a ∈ U i,
      residue (U i) ⟨a, ha⟩ = f i (residue (W i) ⟨b, hb⟩)) ∧
      ∃ S : Set A, S.Finite ∧ S.ncard ≤ n ∧
        ∀ g : RingAut A, (∀ z : C, g z = z) → G g → g a ∈ S := by
  obtain ⟨J, R, _, _, _, q, s, y, w, hcard, hw, hfix, hq, he, hv⟩ := hp
  have hy : ∀ᶠ i in l, Aperiodic p (y i q) := by
    filter_upwards [he, hb] with i hi hi'
    obtain ⟨_, hr⟩ := hi
    obtain ⟨_, ht⟩ := hi'
    rw [hr]
    exact ht.map_embedding (f i)
  obtain ⟨a, ha, S, hS, hn, hg⟩ := lift_of_projected_products hl hg hd hx h R s y w hw hv hq hy
  refine ⟨a, ?_, S, hS, hn.trans hcard, fun g hc hs ↦ hg g hc (hfix g hc hs)⟩
  filter_upwards [ha, he] with i hi hi'
  obtain ⟨ha, hu⟩ := hi
  obtain ⟨hb, hv⟩ := hi'
  exact ⟨hb, ha, hu.trans hv⟩

/-- The same bound applies to every given lift. In the periodic
case it suffices that the bound be positive. -/
theorem bound_of_projected_residue {l : Ultrafilter I}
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
    {n : ℕ} {G : RingAut A → Prop} (hn : 0 < n)
    (hp : (∀ᶠ i in l, AperiodicResidue p (W i) b) → ProjectedResidue p l U W f b n G) :
    ∃ S : Set A, S.Finite ∧ S.ncard ≤ n ∧
      ∀ g : RingAut A, (∀ z : C, g z = z) → G g → g a ∈ S := by
  by_cases hb : ∀ᶠ i in l, AperiodicResidue p (W i) b
  · obtain ⟨v, hv, hS⟩ := ProjectedResidue.lift hl hg hd hx h f (hp hb) hb
    have heq : a = v := by
      apply eq_of_eventual_reductions (hg.mono hl)
      filter_upwards [he, hv] with i hi hi'
      obtain ⟨_, ha, hr⟩ := hi
      obtain ⟨_, hv, hr'⟩ := hi'
      exact ⟨ha, hv, hr.trans hr'.symm⟩
    rwa [heq]
  refine ⟨{a}, Set.finite_singleton _, ?_, fun g hc _ ↦ ?_⟩
  · rw [Set.ncard_singleton]
    exact hn
  exact fixed_of_periodic_moving_lift hl hg hd hx h f he hb g hc

end Nyll.NeukirchUchida.Positive
