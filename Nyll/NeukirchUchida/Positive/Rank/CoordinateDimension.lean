/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.IndependentAt
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.AlgebraicCoordinates
public import Mathlib.Algebra.Algebra.ZMod

/-! # Residue coordinates exclude an additional parameter -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing AlgebraicCurve

universe u

variable {A D : Type*} [Field A] [Field D] {p d : ℕ} [Fact p.Prime]
    {U : ValuationSubring A} {t : Fin d → A}

/-- A relative constant field cannot absorb an independent tuple
of the full residue dimension and still have a transcendental
parameter left in the original residue field. The transport field
may be larger, even an algebraic closure. -/
theorem IndependentAt.no_parameter (hi : IndependentAt p U t)
    (R C : Type u) [Field R] [Field C] [Algebra C R] [Algebra C D]
    [Algebra (ZMod p) R] (hd : Algebra.trdeg (ZMod p) R = d)
    (e : D ≃+* ResidueField U)
    (ha : ∀ j, ∃ hj : t j ∈ U, IsAlgebraic C (e.symm (residue U ⟨t j, hj⟩)))
    {z : R} (hz : Transcendental C z) : False := by
  obtain ⟨j, s, hs, ht⟩ := hi
  have : CharP R p := charP_of_injective_ringHom (algebraMap (ZMod p) R).injective p
  have : CharP C p := (algebraMap C R).charP (algebraMap C R).injective p
  let _ : Algebra (ZMod p) C := ZMod.algebra _ _
  let _ : Algebra (ZMod p) D :=
    (e.symm.toRingHom.comp (algebraMap (ZMod p) (ResidueField U))).toAlgebra
  let g : ResidueField U →ₐ[ZMod p] D := { toRingHom := e.symm.toRingHom, commutes' _ := rfl }
  have : IsScalarTower (ZMod p) C R := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : IsScalarTower (ZMod p) C D := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have hl : (d : Cardinal) ≤ Algebra.trdeg (ZMod p) C := by
    apply dimension_of_algebraic_coordinates (ht.map' (f := g) g.injective)
    intro i
    obtain ⟨hx, he⟩ := ha i
    change IsAlgebraic C (e.symm (residue U (s i)))
    rw [show s i = ⟨_, hx⟩ from Subtype.ext (hs i)]
    exact he
  have he := trdeg_add_eq (ZMod p) C (A := R)
  have hC := hl.antisymm ((self_le_add_right _ _).trans_eq (he.trans hd))
  rw [← hC, hd] at he
  have he' : Algebra.trdeg C R = 0 := Cardinal.eq_of_add_eq_add_left
    (he.trans (add_zero _).symm) Cardinal.natCast_lt_aleph0
  have := trdeg_eq_zero_iff.mp he'
  exact hz (Algebra.IsAlgebraic.isAlgebraic _)

end Nyll.NeukirchUchida.Positive
