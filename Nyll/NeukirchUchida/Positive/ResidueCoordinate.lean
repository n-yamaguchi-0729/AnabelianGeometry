/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.PureResidue
public import Mathlib.Algebra.Ring.Aut

/-! # Transporting residue perfections to a common overfield -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {M E A : Type*} [Field M] [Field E] [Field A] [Algebra M A] [Algebra E A]
    (U : ValuationSubring A) (g : RingAut A) (σ : M →+* E)
    (hσ : ∀ x, algebraMap E A (σ x) = g (algebraMap M A x))

local notation "T" => U.comap g.toRingHom
local notation "V" => ValuationSubring.comap T (algebraMap M A)
local notation "S" => U.comap (algebraMap E A)

include hσ in
/-- The residue of a conjugate coordinate agrees with its value in the
common overfield. -/
theorem residue_coordinate (b : T) {y : M} (hb : (b : A) = algebraMap M A y)
    (hu : IsUnit b) :
    ∃ a : U, (a : A) = algebraMap E A (σ y) ∧ IsUnit a ∧
      residue U a = ResidueField.map (U.comapHom g.toRingHom) (residue T b) := by
  refine ⟨U.comapHom g.toRingHom b, ?_, hu.map _, rfl⟩
  change g (b : A) = _
  rw [hb, hσ]

include hσ in
/-- A change of coordinates on the closure maps the perfected residue
of the original field into the perfected residue of the common field. -/
theorem map_perfected_residue (p : ℕ) [Fact p.Prime] [CharP M p]
    {z : ResidueField T} (hz : z ∈ perfectClosure (ResidueField V) (ResidueField T)) :
    ResidueField.map (U.comapHom g.toRingHom) z ∈
      perfectClosure (ResidueField S) (ResidueField U) := by
  have : CharP E p := charP_of_injective_ringHom σ.injective p
  have : CharP (ResidueField V) p := residue_charP V
  have : CharP (ResidueField S) p := residue_charP S
  obtain ⟨m, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).mp hz
  obtain ⟨a, rfl⟩ := residue_surjective y
  have ha : σ (a : M) ∈ S := by
    rw [ValuationSubring.mem_comap, hσ]
    exact a.property
  refine (mem_perfectClosure_iff_pow_mem p).mpr ⟨m, residue S ⟨_, ha⟩, ?_⟩
  rw [← map_pow, ← hy, Horizontal.residue_algebraMap,
    Horizontal.residue_algebraMap, ResidueField.map_residue]
  exact congrArg (residue U) (Subtype.ext (hσ _))

end Nyll.NeukirchUchida.Positive
