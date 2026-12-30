/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Nyll.NeukirchUchida.Horizontal.Conjugates

/-!
# The residue extension over the original base field

The normality statement applies to any Galois extension. For algebraically
closed ambient fields the residue field itself is algebraically closed.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing Polynomial

variable {A : Type*} [Field A]

/-- Reduction of monic polynomials gives algebraic closedness at every
valuation of an algebraically closed field. -/
theorem isAlgClosed_residueField [IsAlgClosed A] (U : ValuationSubring A) :
    IsAlgClosed (ResidueField U) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  obtain ⟨q, hq, hdeg, hm⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := residue U) p).mpr fun n ↦ residue_surjective _) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (q.map (algebraMap U A))
    (by rw [hm.degree_map, hdeg]; exact (degree_pos_of_irreducible hi).ne')
  rw [IsRoot, eval_map_algebraMap] at hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral U x from ⟨q, hm, hx⟩)
  rw [aeval_def, eval₂_at_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hx
  exact ⟨residue _ y, by rw [← hq, eval_map, eval₂_at_apply, hx, map_zero]⟩

variable (K : Type*) [Field K] [Algebra K A] (U : ValuationSubring A)

local notation "V" => U.comap (algebraMap K A)
local notation "R" => integralConjugates K U
local notation "Q" => RingHom.ker (reduceConjugates K U)

/-- The residue field over the residue of the restricted valuation. -/
scoped instance residueAlgebra : Algebra (ResidueField V) (ResidueField U) :=
  (ResidueField.map (U.comapHom (algebraMap K A))).toAlgebra

theorem residue_algebraMap (x : V) :
    algebraMap (ResidueField V) (ResidueField U) (residue V x) =
      residue U (U.comapHom (algebraMap K A) x) := rfl

variable [IsGalois K A]

attribute [local instance] Ideal.Quotient.field

scoped instance residueQuotientAlgebra : Algebra (ResidueField V) (R ⧸ Q) :=
  inferInstanceAs (Algebra (V ⧸ maximalIdeal V) (R ⧸ Q))

/-- The quotient comparison respects the actual residue field of the base valuation. -/
def residueQuotientAlgEquiv : (R ⧸ Q) ≃ₐ[ResidueField V] ResidueField U :=
  AlgEquiv.ofCommutes (e := residueQuotientEquiv K U) (by
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rfl)

/-- The residue extension of a Galois extension is normal, including for valuations
of arbitrary rank and infinite algebraic extensions. -/
theorem normal_residueField : Normal (ResidueField V) (ResidueField U) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : Normal (ResidueField V) (R ⧸ Q) :=
    RamificationTheory.Ideal.Quotient.normal_of_profinite (G := Gal(A/K)) (maximalIdeal V) Q
  exact Normal.of_algEquiv (residueQuotientAlgEquiv K U)

/-- In particular the extension of residue fields supplies an algebraic
closure when the ambient Galois field is algebraically closed. -/
theorem isAlgClosure_residueField [IsAlgClosed A] :
    IsAlgClosure (ResidueField V) (ResidueField U) := by
  have := normal_residueField K U
  exact ⟨isAlgClosed_residueField U, inferInstance⟩

end Nyll.NeukirchUchida.Horizontal
