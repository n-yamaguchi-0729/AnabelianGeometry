/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.MatchesReduction
public import Mathlib.FieldTheory.Perfect

/-! # Aligning independent pairs of residue profiles -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {A B ι : Type*} [Field A] [Field B] {p : ℕ} [Fact p.Prime]
    [CharP A p] [PerfectRing A p]
    {U : ι → ValuationSubring A} {W : ι → ValuationSubring B}
    (f : ∀ u, ResidueField (W u) ≃+* ResidueField (U u)) (v : ι)

/-- The two functions may be lifted independently for each pair.
The only shared datum is a Frobenius shift at each divisor. -/
def InterpolatesPair (p : ℕ) (b c : B) : Prop :=
  ∃ a d : A, ∀ u, ∃ i j : ℕ,
    MatchesReduction p (f u) b a i j ∧ MatchesReduction p (f u) c d i j

/-- Make the shift trivial at one chosen place without changing
which pairs can be matched simultaneously. -/
theorem normalize_pair {b c : B} (h : InterpolatesPair f p b c) :
    ∃ a d : A, MatchesReduction p (f v) b a 0 0 ∧ MatchesReduction p (f v) c d 0 0 ∧
      ∀ u, ∃ i j : ℕ,
        MatchesReduction p (f u) b a i j ∧ MatchesReduction p (f u) c d i j := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨m, n, hx, hy⟩ := hxy v
  let e := (iterateFrobeniusEquiv A p n).trans (iterateFrobeniusEquiv A p m).symm
  have he (a : A) : a ^ p ^ n = (e a) ^ p ^ m :=
    ((iterateFrobeniusEquiv A p m).apply_symm_apply (iterateFrobeniusEquiv A p n a)).symm
  have hn (z : B) (a : A) (hz : MatchesReduction p (f v) z a m n) :
      MatchesReduction p (f v) z (e a) 0 0 := by
    have ht := hz.shift (he a)
    rw [add_comm n m] at ht
    exact ht.cancel
  refine ⟨e x, e y, hn _ _ hx, hn _ _ hy, fun u ↦ ?_⟩
  obtain ⟨i, j, hh, hh'⟩ := hxy u
  exact ⟨i + n, j + m, hh.shift (he x), hh'.shift (he y)⟩

variable (hdet : ∀ a d : A, (∀ u, ∀ ha : a ∈ U u, ∃ hd : d ∈ U u,
      Related p (residue (U u) ⟨a, ha⟩) (residue (U u) ⟨d, hd⟩)) → Related p a d)

omit [PerfectRing A p] in
include hdet in
private theorem unique_lift {b : B} {a d : A} (hb : AperiodicResidue p (W v) b)
    (h : MatchesReduction p (f v) b a 0 0) (h' : MatchesReduction p (f v) b d 0 0)
    (ha : ∀ u, ∃ i j, MatchesReduction p (f u) b a i j)
    (hd : ∀ u, ∃ i j, MatchesReduction p (f u) b d i j) : a = d := by
  apply MatchesReduction.unique hb h h'
  apply hdet
  intro u hu
  obtain ⟨i, j, he⟩ := ha u
  obtain ⟨m, n, he'⟩ := hd u
  have hx := he.1.mpr hu
  have hy := he'.1.mp hx
  exact ⟨hy, (Related.symm ⟨i, j, he.2 hx hu⟩).trans ⟨m, n, he'.2 hx hy⟩⟩

variable [CharP B p]

include hdet in
/-- Pairwise interpolation forces one common choice of shifts and
one common family of lifts. Normalizing the two lifts at a fixed
place removes the global Frobenius ambiguity. At every other place
a nonconstant residual value then pins the local shift. -/
theorem simultaneous_of_pairs (hw : ∀ u, ∃ x, AperiodicResidue p (W u) x)
    (h : ∀ b c, AperiodicResidue p (W v) b → AperiodicResidue p (W v) c →
      InterpolatesPair f p b c) :
    ∃ i j : ι → ℕ, ∀ b, AperiodicResidue p (W v) b →
      ∃ a, ∀ u, MatchesReduction p (f u) b a (i u) (j u) := by
  let s := {b | AperiodicResidue p (W v) b}
  have hex (b : s) : ∃ a, MatchesReduction p (f v) b a 0 0 ∧
      ∀ u, ∃ i j, MatchesReduction p (f u) b a i j := by
    obtain ⟨a, _, ha, _, hab⟩ := normalize_pair f v (h b b b.property b.property)
    refine ⟨a, ha, fun u ↦ ?_⟩
    obtain ⟨i, j, ht, _⟩ := hab u
    exact ⟨i, j, ht⟩
  choose a ha he using hex
  have pair (b c : s) (u : ι) : ∃ i j, MatchesReduction p (f u) b (a b) i j ∧
      MatchesReduction p (f u) c (a c) i j := by
    obtain ⟨x, y, hx, hy, hxy⟩ := normalize_pair f v (h b c b.property c.property)
    have he₁ : a b = x := by
      apply unique_lift f v hdet b.property (ha b) hx (he b)
      intro w
      obtain ⟨i, j, ht, _⟩ := hxy w
      exact ⟨i, j, ht⟩
    have he₂ : a c = y := by
      apply unique_lift f v hdet c.property (ha c) hy (he c)
      intro w
      obtain ⟨i, j, _, ht⟩ := hxy w
      exact ⟨i, j, ht⟩
    rw [he₁, he₂]
    exact hxy u
  have hall (u : ι) : ∃ i j, ∀ b : s, MatchesReduction p (f u) b (a b) i j := by
    obtain ⟨z, hz, hz'⟩ := simultaneous_aperiodic (hw v) (hw u)
    let c : s := ⟨z, hz⟩
    obtain ⟨i, j, ht⟩ := he c u
    refine ⟨i, j, fun b ↦ ?_⟩
    obtain ⟨m, n, ht', hb⟩ := pair c b u
    exact MatchesReduction.align hz' ht ht' hb
  choose i j hij using hall
  exact ⟨i, j, fun b hb ↦ ⟨a ⟨b, hb⟩, fun u ↦ hij u ⟨b, hb⟩⟩⟩

end Nyll.NeukirchUchida.Positive
