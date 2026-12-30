/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ReciprocalLift

/-! # From poles and one residue value to all constant fibres -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K A B : Type*} [Field K] [Field A] [Field B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra.EssFiniteType k K] [Algebra K A] [Algebra.IsAlgebraic K A]
    [Algebra k A] [IsScalarTower k K A] [Algebra l B]
    (p : ℕ) [Fact p.Prime] [CharP B p]

local notation "D" => {V : ValuationSubring A // IsDivisorial k (V.comap (algebraMap K A))}

/-- Suppose each function with nonconstant reduction at a fixed
divisor can be lifted with its prescribed poles and that one
residue value. Then any such lift has all the prescribed constant
fibres, including at divisors where no residue value was specified.
For the fibre at `c`, also lift the reciprocal of `b - c` and
the sum of `b - c` with that reciprocal. -/
theorem constant_fibres_of_support (W : D → ValuationSubring B) (v : D)
    (f : ResidueField (W v) ≃+* ResidueField v.val)
    (h : ∀ b, AperiodicResidue p (W v) b → ∃ a : A,
      (∀ u : D, b ∈ W u ↔ a ∈ u.val) ∧ MatchesReduction p f b a 0 0)
    (e : algebraicClosure l B ≃+* algebraicClosure k A)
    (he : ∀ c, constantReduction k v.val (e c) = f (constantReduction l (W v) c))
    {b : B} {a : A} (hb : AperiodicResidue p (W v) b)
    (ha : ∀ u : D, b ∈ W u ↔ a ∈ u.val) (hf : MatchesReduction p f b a 0 0)
    (u : D) (c : algebraicClosure l B) :
    b - (c : B) ∈ (W u).nonunits ↔ a - (e c : A) ∈ u.val.nonunits := by
  let x := b - (c : B)
  have hx := hb.sub_constant c
  have hn : x ≠ 0 := by
    intro hz
    obtain ⟨hm, ht⟩ := hx
    have : CharP (ResidueField (W v)) p := residue_charP _
    let _ : Algebra (ZMod p) (ResidueField (W v)) := ZMod.algebra _ _
    apply (ht.transcendental (ZMod p)).ne_zero
    rw [show (⟨_, hm⟩ : W v) = 0 from Subtype.ext hz, map_zero]
  obtain ⟨d, hd, hd'⟩ := h x⁻¹ hx.inv
  obtain ⟨z, hz, hz'⟩ := h _ hx.add_inv
  obtain ⟨r, hr, hr'⟩ := residue_product_one (e c) c (he c) hf hd' hb.choose hx.inv.choose hn
  have hr₁ : (r : A) = 1 := by
    apply eq_one_of_support (K := K) k (hz'.aperiodic hx.add_inv) r hr'
    intro V hV hzt
    let t : D := ⟨V, hV⟩
    obtain ⟨hx₁, hx₂⟩ := (add_inv_mem_iff (W t)).mp ((hz t).mpr hzt)
    have hbt : b ∈ W t := by
      have h' := (W t).add_mem _ _ hx₁ (integral_constant l (W t) c)
      rwa [sub_add_cancel] at h'
    rw [hr]
    exact V.mul_mem _ _ (V.sub_mem ((ha t).mp hbt) (integral_constant k V (e c)))
      ((hd t).mp hx₂)
  have hprod := hr.symm.trans hr₁
  have hne : a - (e c : A) ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  rw [(W u).mem_nonunits_iff_or, u.val.mem_nonunits_iff_or, or_iff_right hn, or_iff_right hne,
    inv_eq_of_mul_eq_one_right hprod]
  exact not_congr (hd u)

end Nyll.NeukirchUchida.Positive
