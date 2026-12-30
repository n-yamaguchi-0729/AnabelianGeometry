/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorMatch
public import Nyll.NeukirchUchida.Horizontal.LimitRelation

/-! # Constants in the residues of an algebraic closure -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Filter
open scoped Horizontal
open Horizontal (fiberConstants limitRing residueAlgebra)

variable {ι L B : Type*} [Field L] [Field B] [Algebra L B]
    {k : Type*} [Field k] [Algebra k L] (F : IntermediateField k L)
    (W : ValuationSubring B)

local notation "V" => W.comap (algebraMap L B)
local notation "T" => ValuationSubring.comap V (algebraMap F L)
local notation "C" => fiberConstants F V

local instance : Algebra (ResidueField T) (ResidueField W) :=
  residueAlgebra F W

/-- The coefficient field of the fibre acts through its inclusion
in the residue of the base valuation. -/
noncomputable abbrev fibreAlgebra : Algebra C (ResidueField W) :=
  ((algebraMap (ResidueField V) (ResidueField W)).comp
    (algebraMap C (ResidueField V))).toAlgebra

/-- The tower on residue fields is compatible with the original tower. -/
theorem fibre_residue_tower :
    IsScalarTower (ResidueField T) (ResidueField V) (ResidueField W) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  obtain ⟨a, rfl⟩ := residue_surjective x
  rfl

/-- A relation over the reduced coefficient field also holds after
enlarging it by the relative algebraic constants. -/
theorem algebraic_over_fibre {x : ResidueField W}
    (hx : IsAlgebraic (ResidueField T) x) :
    let _ := fibreAlgebra F W
    IsAlgebraic C x := by
  intro algFibre
  have hT : IsScalarTower (ResidueField T) C (ResidueField W) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have := fibre_residue_tower F W
    exact IsScalarTower.algebraMap_apply (ResidueField T) (ResidueField V) (ResidueField W) a
  exact @IsAlgebraic.tower_top _ _ _ _ _ _ _ _ _ hT _ hx

variable [IsAlgClosure L B]

/-- The constant condition at a limiting place is inherited by every
fixed integral element of the algebraic closure, on almost all fibres. -/
theorem eventual_fibre_constant (p : ℕ) [Fact p.Prime] [CharP L p]
    {u : Ultrafilter ι} (Z : ι → ValuationSubring B)
    (ha : Algebra.IsAlgebraic
      (ResidueField (((limitRing u Z).comap (algebraMap L B)).comap (algebraMap F L)))
      (ResidueField ((limitRing u Z).comap (algebraMap L B))))
    {x : B} (hx : x ∈ limitRing u Z) :
    ∀ᶠ i in u, ∃ hi : x ∈ Z i,
      letI := fibreAlgebra F (Z i)
      IsAlgebraic (fiberConstants F ((Z i).comap (algebraMap L B))) (residue (Z i) ⟨x, hi⟩) := by
  let U := limitRing u Z
  let V₀ := U.comap (algebraMap L B)
  have := (residue_perfection_galois L U p).1
  have := fibre_residue_tower F U
  have : Algebra.IsAlgebraic (ResidueField (U.comap (algebraMap F B))) (ResidueField U) :=
    Algebra.IsAlgebraic.trans (ResidueField (V₀.comap (algebraMap F L)))
      (ResidueField V₀) (ResidueField U)
  filter_upwards [Horizontal.eventual_algebraic_residue F hx
    (Algebra.IsAlgebraic.isAlgebraic _)] with i hi
  obtain ⟨hi, h⟩ := hi
  exact ⟨hi, algebraic_over_fibre F (Z i) h⟩

end Nyll.NeukirchUchida.Positive
