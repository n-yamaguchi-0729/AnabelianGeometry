/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.BaseChange
public import Nyll.NeukirchUchida.Cyclotomic.ProP
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-! # Restricting the two actions of a decomposition group -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring
open HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    (E : FiniteGaloisIntermediateField K A) (U : ValuationSubring A)

local notation "W" => U.comap (algebraMap E A)

/-- Restriction of the decomposition group to a finite normal level. -/
def levelD : U.decompositionSubgroup K →* (W).decompositionSubgroup K :=
  galoisPullback_decompositionGroupMap (RingHom.id K) (algebraMap E A) rfl U

/-- Restriction of the inertia group to the same finite level. -/
def levelI : U.inertiaSubgroup K →* (W).inertiaSubgroup K :=
  galoisPullback_inertiaGroupMap (RingHom.id K) (algebraMap E A) rfl U

/-- The underlying field action agrees with ordinary restriction. -/
theorem levelD_apply (g : U.decompositionSubgroup K) (x : E) :
    algebraMap E A ((levelD E U g).val x) = g.val (algebraMap E A x) :=
  decompositionGroupMap_commutes (RingHom.id K) (algebraMap E A) rfl U g x

/-- The residue field action is the restriction of the original one. -/
theorem levelD_reduction (g : U.decompositionSubgroup K) (z : ResidueField W) :
    ResidueField.map (U.comapHom (algebraMap E A)) (residueAction K W (levelD E U g) z) =
      residueAction K U g (ResidueField.map (U.comapHom (algebraMap E A)) z) := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  rw [ResidueField.map_residue]
  change ResidueField.map _ (residue W (levelD E U g • a)) = residue U (g • U.comapHom _ a)
  rw [ResidueField.map_residue]
  exact congrArg (residue U) (Subtype.ext (levelD_apply E U g (a : E)))

/-- The image of an ℓ-primary element has ℓ-power order. -/
theorem levelI_order {t : U.inertiaSubgroup K} {ℓ : ℕ}
    (ht : Cyclotomic.IsPElement ℓ t.val.val) :
    ∃ n : ℕ, levelI E U t ^ (ℓ ^ n) = 1 := by
  let J : OpenSubgroup Gal(A/K) :=
    ⟨E.toIntermediateField.fixingSubgroup, E.toIntermediateField.fixingSubgroup_isOpen⟩
  obtain ⟨n, hn⟩ := ht J
  refine ⟨n, ?_⟩
  rw [← map_pow]
  apply Subtype.ext
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E A).injective
  refine (levelD_apply E U (t ^ ℓ ^ n).val x).trans ?_
  exact (IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField _).mp hn _ x.property

end Nyll.NeukirchUchida.Positive
