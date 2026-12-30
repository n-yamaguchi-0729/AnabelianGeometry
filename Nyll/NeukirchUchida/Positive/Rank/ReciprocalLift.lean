/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.SupportAnchor
public import Nyll.NeukirchUchida.Positive.Rank.ConstantFibres

/-! # Recognizing reciprocals from pole sets at one auxiliary divisor -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField

variable {A B : Type*} [Field A] [Field B] {p : ℕ}
    {U : ValuationSubring A} {W : ValuationSubring B}
    {f : ResidueField W ≃+* ResidueField U} {a d z : A} {b : B}

/-- Exact agreement is the case of zero Frobenius shifts. -/
theorem MatchesReduction.exact_value (h : MatchesReduction p f b a 0 0)
    (hb : b ∈ W) (ha : a ∈ U) :
    f (residue W ⟨b, hb⟩) = residue U ⟨a, ha⟩ := by
  simpa only [pow_zero, pow_one] using h.2 hb ha

theorem MatchesReduction.aperiodic (h : MatchesReduction p f b a 0 0)
    (hb : AperiodicResidue p W b) : AperiodicResidue p U a := by
  obtain ⟨hw, ht⟩ := hb
  have ha := h.1.mp hw
  exact ⟨ha, by rw [← h.exact_value hw ha]; exact ht.map f⟩

/-- The map at the auxiliary divisor is compatible with translating
by a constant and then multiplying by the reciprocal. -/
theorem residue_product_one {k l : Type*} [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k A] [Algebra l B] (x : algebraicClosure k A) (y : algebraicClosure l B)
    (he : constantReduction k U x = f (constantReduction l W y))
    (h : MatchesReduction p f b a 0 0) (h' : MatchesReduction p f (b - (y : B))⁻¹ d 0 0)
    (hb : b ∈ W) (hi : (b - (y : B))⁻¹ ∈ W) (hn : b - (y : B) ≠ 0) :
    ∃ u : U, (u : A) = (a - (x : A)) * d ∧ residue U u = 1 := by
  let r : W := ⟨b, hb⟩
  let s : W := ⟨y, integral_constant l W y⟩
  let t : W := ⟨_, hi⟩
  let r' : U := ⟨a, h.1.mp hb⟩
  let s' : U := ⟨x, integral_constant k U x⟩
  let t' : U := ⟨d, h'.1.mp hi⟩
  have h₀ : (r - s) * t = 1 := Subtype.ext (mul_inv_cancel₀ hn)
  have h₁ : f (residue W r) = residue U r' := h.exact_value hb (h.1.mp hb)
  have h₂ : f (residue W s) = residue U s' := he.symm
  have h₃ : f (residue W t) = residue U t' := h'.exact_value hi (h'.1.mp hi)
  refine ⟨(r' - s') * t', rfl, ?_⟩
  rw [map_mul, map_sub, ← h₁, ← h₂, ← h₃, ← map_sub, ← map_mul,
    ← map_sub, ← map_mul, h₀, map_one, map_one]

variable {K : Type*} [Field K] (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra K A] [Algebra.IsAlgebraic K A]
    [Algebra k A] [IsScalarTower k K A]

/-- If all poles of a function lie over the poles of a parameter
having nonconstant reduction, then the value one at that same
place forces the function to be one globally. -/
theorem eq_one_of_support (hz : AperiodicResidue p U z) (u : U)
    (he : residue U u = 1)
    (h : ∀ V : ValuationSubring A, IsDivisorial k (V.comap (algebraMap K A)) →
      z ∈ V → (u : A) ∈ V) : (u : A) = 1 := by
  have := hz.trivialOn k
  have ha := isAlgebraic_of_poles k h
  have h₀ : residue U (u - 1) = 0 := by rw [map_sub, he, map_one, sub_self]
  have hn : (u : A) - 1 ∈ U.nonunits :=
    U.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp h₀)
  by_contra h'
  exact Valuation.transcendental_of_ne_one k⟮z⟯ _ (sub_ne_zero.mpr h')
    (U.mem_nonunits_iff.mp hn).ne (ha.sub isAlgebraic_one)

end Nyll.NeukirchUchida.Positive
