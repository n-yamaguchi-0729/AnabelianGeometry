/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.AperiodicProducts
public import Nyll.NeukirchUchida.Positive.Rank.GeometricResidues
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusGerms

/-! # Detecting the support of normalized projections by translations -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisCohomology IsLocalRing

variable {A R J : Type*} [Field A] [Field R] [Algebra R A]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A] (U : ValuationSubring A)

local notation "C" => algebraicClosure (ZMod p) A

/-- A representative of a positive power of a nonconstant value,
up to a scalar constant, cannot be the trivial unit. -/
theorem projection_ne_one {x : ResidueField U} (hx : Aperiodic p x) {m : ℕ} (hm : m ≠ 0)
    {y : Rˣ} {z : U} (hz : (z : A) = algebraMap R A y)
    (he : ∃ c : C, x ^ m = residue U z * constantReduction (ZMod p) U c) : y ≠ 1 := by
  rintro rfl
  have hz' : z = 1 := Subtype.ext (hz.trans (map_one _))
  obtain ⟨c, hc⟩ := he
  rw [hz', map_one, one_mul] at hc
  let _ : Algebra (ZMod p) (ResidueField U) :=
    ((constantReduction (ZMod p) U).comp (algebraMap (ZMod p) C)).toAlgebra
  apply hx.transcendental (ZMod p)
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hm)
  rw [hc]
  exact mem_algebraicClosure_iff.mp
    (map_constant_mem (ZMod p) (ZMod p) (constantReduction (ZMod p) U) c)

/-- A translate with nonconstant product detects an orbit in the
support, even when the representative and its power vary with the
translate and the residue characteristic divides that power. -/
theorem supported_of_translated_projections [IsAlgClosed A]
    (ρ : C ≃+* C) (S : Set (C ≃+* C)) (s : Finset J) (x : J → ResidueField U)
    (w : Finset C) (hw : s.card < w.card) {q : J} (hq : q ∈ s) (hx : Aperiodic p (x q))
    (h : ∀ b ∈ w, ∃ (m : ℕ) (y : Rˣ), m ≠ 0 ∧
      (y ≠ 1 → ∃ r ∈ S, SameFrobeniusOrbit p r ρ) ∧
      ∃ z : U, (z : A) = algebraMap R A y ∧ IsUnit z ∧ ∃ c : C,
        (∏ j ∈ s, (x j - constantReduction (ZMod p) U b)) ^ m =
          residue U z * constantReduction (ZMod p) U c) :
    ∃ r ∈ S, SameFrobeniusOrbit p r ρ := by
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  obtain ⟨b, hb, ht⟩ := exists_aperiodic_product (constantReduction (ZMod p) U)
    s x w hw hq hx
  obtain ⟨m, y, hm, hy, z, hz, _, he⟩ := h b hb
  exact hy (projection_ne_one U ht hm hz he)

end Nyll.NeukirchUchida.Positive
