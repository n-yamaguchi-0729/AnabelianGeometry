/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.BlowupDivisor
public import Nyll.NeukirchUchida.Horizontal.GenericCentres

/-! # Simultaneous reduction to algebraic constants at a prime divisor -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField
open Horizontal (exists_generic_centres generic_centres)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    [Algebra (ZMod p) A]

/-- Given finitely many elements of the algebraic closure, one
divisor makes them all regular with algebraic constant reductions.
Additional nonvanishing conditions can be imposed by including the
corresponding inverses. -/
theorem closed_reduction (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1))
    {s : Set A} (hs : s.Finite) :
    ∃ U : ValuationSubring A, IsDivisorial (ZMod p) (U.comap (algebraMap K A)) ∧
      ∀ a ∈ s, ∃ b : algebraicClosure (ZMod p) A, a - (b : A) ∈ U.nonunits := by
  classical
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  let C := algebraicClosure (ZMod p) A
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  have ha := lift_trdeg_add_eq (ZMod p) K A
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, hd, Cardinal.lift_natCast] at ha
  have hA : Algebra.trdeg (ZMod p) A = ↑(d + 1) := Cardinal.lift_eq_natCast_iff.mp ha.symm
  have hC : Algebra.trdeg C A = ↑(d + 1) := by
    rw [← hA, ← trdeg_add_eq (ZMod p) C, trdeg_eq_zero (R := ZMod p), zero_add]
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis C A
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hT.cardinalMk_eq_trdeg.trans hC)
  have hx := hT.comp_equiv e.symm
  obtain ⟨c, hc⟩ := exists_generic_centres C (Fin (d + 1))
  choose U hu hm hr using fun i ↦ blowup_divisor hd hx (c i)
  have h : ∀ᶠ i in atTop, ∀ a ∈ s, ∃ b : C, a - (b : A) ∈ (U i).nonunits :=
    (eventually_all_finite hs).mpr fun a _ ↦ generic_centres hc U hm hr hx a
  obtain ⟨i, hi⟩ := h.exists
  exact ⟨U i, hu i, hi⟩

end Nyll.NeukirchUchida.Positive
