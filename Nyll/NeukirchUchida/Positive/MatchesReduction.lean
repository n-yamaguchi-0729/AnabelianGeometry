/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.AperiodicResidue
public import Nyll.NeukirchUchida.Horizontal.ResidueKummer

/-! # Determining Frobenius shifts by a single residue value -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {A B : Type*} [Field A] [Field B] {U : ValuationSubring A} {W : ValuationSubring B}

/-- The pairing of two functions at one divisor. Regularity agrees,
and their values correspond after a specified Frobenius shift. -/
def MatchesReduction (p : ℕ) (f : ResidueField W ≃+* ResidueField U)
    (b : B) (a : A) (i j : ℕ) : Prop :=
  (b ∈ W ↔ a ∈ U) ∧ ∀ hb : b ∈ W, ∀ ha : a ∈ U,
    f (residue W ⟨b, hb⟩) ^ p ^ i = residue U ⟨a, ha⟩ ^ p ^ j

variable {p i j m n : ℕ} [Fact p.Prime] {b c : B} {a d : A}
    {f : ResidueField W ≃+* ResidueField U}

/-- A global translation along a Frobenius orbit translates the
local exponents by the same amount. -/
theorem MatchesReduction.shift (h : MatchesReduction p f b a i j)
    (he : a ^ p ^ m = d ^ p ^ n) :
    MatchesReduction p f b d (i + m) (j + n) := by
  have hmem : a ∈ U ↔ d ∈ U := by
    constructor
    · intro ha
      apply Horizontal.mem_of_pow_mem (n := p ^ n) U
      rw [← he]
      exact U.pow_mem ha _
    intro hd
    apply Horizontal.mem_of_pow_mem (n := p ^ m) U
    rw [he]
    exact U.pow_mem hd _
  refine ⟨h.1.trans hmem, fun hb hd ↦ ?_⟩
  have ha := h.1.mp hb
  have h' : residue U ⟨a, ha⟩ ^ p ^ m = residue U ⟨d, hd⟩ ^ p ^ n := by
    rw [← map_pow, ← map_pow]
    exact congrArg (residue U) (Subtype.ext he)
  rw [pow_add, pow_add, pow_mul, pow_mul, h.2 hb ha, pow_right_comm, h', pow_right_comm]

variable [CharP A p]

/-- Equal exponents can be cancelled. -/
theorem MatchesReduction.cancel (h : MatchesReduction p f b a i i) :
    MatchesReduction p f b a 0 0 := by
  have : CharP (ResidueField U) p := residue_charP _
  refine ⟨h.1, fun hb ha ↦ ?_⟩
  rw [pow_zero, pow_one, pow_one]
  exact iterateFrobenius_inj _ p i (h.2 hb ha)

/-- A nonconstant residual value determines the shift. Two choices
working on the same anchor work on precisely the same pairs. -/
theorem MatchesReduction.align (hb : AperiodicResidue p W b)
    (h : MatchesReduction p f b a i j) (h' : MatchesReduction p f b a m n)
    (hc : MatchesReduction p f c d m n) :
    MatchesReduction p f c d i j := by
  obtain ⟨hu, hv⟩ := hb
  have ha := h.1.mp hu
  have hmn : i + n = m + j := by
    apply hv.map f
    change f (residue W ⟨b, hu⟩) ^ p ^ (i + n) = f (residue W ⟨b, hu⟩) ^ p ^ (m + j)
    rw [pow_add, pow_add, pow_mul, pow_mul, h.2 hu ha, h'.2 hu ha, pow_right_comm]
  have : CharP (ResidueField U) p := residue_charP _
  refine ⟨hc.1, fun hx hy ↦ ?_⟩
  apply iterateFrobenius_inj _ p n
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, hmn,
    pow_add, pow_mul, hc.2 hx hy, pow_right_comm]

/-- If two Frobenius conjugates have the same prescribed nonconstant
residue then they are equal. -/
theorem MatchesReduction.unique (hb : AperiodicResidue p W b)
    (h : MatchesReduction p f b a 0 0) (h' : MatchesReduction p f b d 0 0)
    (hr : Related p a d) : a = d := by
  obtain ⟨i, j, he⟩ := hr
  obtain ⟨hx, hy⟩ := hb
  have ha := h.1.mp hx
  have hd := h'.1.mp hx
  have e := h.2 hx ha
  have e' := h'.2 hx hd
  rw [pow_zero, pow_one, pow_one] at e e'
  have hij : i = j := by
    apply hy.map f
    change f (residue W ⟨b, hx⟩) ^ p ^ i = f (residue W ⟨b, hx⟩) ^ p ^ j
    conv_lhs => rw [e, ← map_pow]
    conv_rhs => rw [e', ← map_pow]
    exact congrArg (residue U) (Subtype.ext he)
  exact iterateFrobenius_inj _ p j (hij ▸ he)

end Nyll.NeukirchUchida.Positive
