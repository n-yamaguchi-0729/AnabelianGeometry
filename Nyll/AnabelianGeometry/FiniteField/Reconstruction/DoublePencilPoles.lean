/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeEqFinrankAdjoinEqMaxNegOrd
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteDimensionalAdjoinSimple
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdNeZeroCastNatAbsNeZero
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilDeckTransport

/-!
# A double pencil with split pole fiber

Two distinct simple poles give a separable extension of degree two in
every characteristic. The deck transformation therefore exchanges them.
-/

@[expose] public section

namespace AlgebraicCurve.DoublePencil

open IntermediateField Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {x : F} {p q : Place K F}

/-- The effective divisor of a pair, including the diagonal. -/
noncomputable def pair (p q : Place K F) : Divisor K F :=
  Finsupp.single p 1 + Finsupp.single q 1

theorem pair_nonneg (p q : Place K F) : 0 ≤ pair p q :=
  add_nonneg (Finsupp.single_nonneg.mpr zero_le_one)
    (Finsupp.single_nonneg.mpr zero_le_one)

theorem pair_comm (p q : Place K F) : pair p q = pair q p := add_comm _ _

/-- A function with exactly these two distinct simple poles. -/
def SplitPoles (x : F) (p q : Place K F) : Prop :=
  p ≠ q ∧ ∀ v, pair p q v = max 0 (-v.ord x)

theorem SplitPoles.left (h : SplitPoles x p q) : p.ord x = -1 := by
  have hx := h.2 p
  rw [pair, add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h.1, add_zero] at hx
  omega

theorem SplitPoles.right (h : SplitPoles x p q) : q.ord x = -1 := by
  have he : SplitPoles x q p := ⟨h.1.symm, by intro v; rw [pair_comm]; exact h.2 v⟩
  exact he.left

theorem SplitPoles.regular (h : SplitPoles x p q) {v : Place K F}
    (hp : v ≠ p) (hq : v ≠ q) : 0 ≤ v.ord x := by
  have hx := h.2 v
  rw [pair, add_apply, Finsupp.single_eq_of_ne hp, Finsupp.single_eq_of_ne hq,
    add_zero] at hx
  omega

theorem SplitPoles.mem (h : SplitPoles x p q) : x ∈ LSpace (pair p q) := by
  apply mem_lSpace_iff_ord.mpr
  refine Or.inr fun v => ?_
  rw [h.2]
  omega

theorem SplitPoles.transcendental (h : SplitPoles x p q) : Transcendental K x :=
  p.transcendental_of_ord_ne_zero (by rw [h.left]; decide)

variable [IsAlgClosed K] [IsCurveOver K F]

theorem degree_pair (p q : Place K F) : degree (pair p q) = 2 := by
  norm_num [pair, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]

variable [Algebra.EssFiniteType K F]

theorem SplitPoles.finrank (h : SplitPoles x p q) : Module.finrank K⟮x⟯ F = 2 := by
  have : Nonempty (Place K F) := ⟨p⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  have : FiniteDimensional K⟮x⟯ F :=
    IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType h.transcendental
  have hd := degree_eq_finrank_adjoin_of_eq_max_neg_ord x h.transcendental (pair p q) h.2
  rw [degree_pair] at hd
  omega

/-- The two poles are exchanged by the same automorphism that acts on
all the other fibers, with no restriction on the characteristic. -/
theorem SplitPoles.exists_deck (h : SplitPoles x p q) :
    ∃ σ : F ≃ₐ[K] F, σ x = x ∧ σ • p = q ∧ ∀ v w : Place K F,
      Place.SamePencilFiber x v w ↔ v = w ∨ σ • v = w := by
  have : FiniteDimensional K⟮x⟯ F :=
    IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType h.transcendental
  have : Algebra.IsSeparable K⟮x⟯ F :=
    Place.isSeparable_adjoin_of_ord_ne_zero_of_cast_natAbs_ne_zero x p (t := x)
      (by rw [h.left]; decide) (by
        rw [h.left, Int.natAbs_neg, Int.natAbs_one, Nat.cast_one]
        exact one_ne_zero)
  obtain ⟨σ, hσ, he⟩ := Place.exists_deck_of_quadratic h.transcendental h.finrank
  have hf : Place.SamePencilFiber x p q :=
    Or.inr ⟨by rw [h.left]; decide, by rw [h.right]; decide⟩
  exact ⟨σ, hσ, ((he _ _).mp hf).resolve_left h.1, he⟩

end AlgebraicCurve.DoublePencil
