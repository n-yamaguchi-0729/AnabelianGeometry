/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.TameFinite
public import Mathlib.FieldTheory.Galois.Infinite
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-!
# Restricting conjugation to finite normal subextensions

The residue action commutes with restriction of an automorphism.
Consequently each finite restriction of inertia is conjugated according to
the action on the roots of unity in the full residue field.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring
open scoped Pointwise
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} (E : IntermediateField K A) [Normal K E]

local notation "W" => U.comap (algebraMap E A)

private noncomputable def down (g : U.decompositionSubgroup K) :
    (W).decompositionSubgroup K := by
  refine ⟨g.val.restrictNormal E, ?_⟩
  have h : g.val⁻¹ • U = U := Subgroup.inv_mem (U.decompositionSubgroup K) g.property
  rw [← Subgroup.inv_mem_iff]
  change (g.val.restrictNormal E)⁻¹ • (W) = W
  ext x
  rw [mem_inv_pointwise_smul_iff, mem_comap, mem_comap]
  change algebraMap E A (g.val.restrictNormal E x) ∈ U ↔ algebraMap E A x ∈ U
  rw [g.val.restrictNormal_commutes]
  exact mem_inv_pointwise_smul_iff.symm.trans (SetLike.ext_iff.mp h _)


private theorem down_residue (g : U.decompositionSubgroup K) (z : ResidueField W) :
    ResidueField.map (U.comapHom (algebraMap E A)) (residueAction K W (down E g) z) =
      residueAction K U g (ResidueField.map (U.comapHom (algebraMap E A)) z) := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  rw [ResidueField.map_residue]
  change ResidueField.map _ (residue W (down E g • a)) = residue U (g • U.comapHom _ a)
  rw [ResidueField.map_residue]
  exact congrArg (residue U) (Subtype.ext (g.val.restrictNormal_commutes E (a : E)))

variable [CharZero (ResidueField U)] [FiniteDimensional K E]

/-- A bound for the order of the finite restriction suffices when testing
the exponent on the residue field. -/
theorem restricted_inertia_conjugation (g τ : U.decompositionSubgroup K)
    (hτ : τ ∈ U.inertiaSubgroup K) {m a : ℕ} (hm : (τ.val.restrictNormal E) ^ m = 1)
    (ha : ∀ z : ResidueField U, z ^ m = 1 → residueAction K U g z = z ^ a) :
    (g.val * τ.val * g.val⁻¹).restrictNormal E = (τ.val ^ a).restrictNormal E := by
  let f := ResidueField.map (U.comapHom (algebraMap E A))
  have : CharZero (ResidueField W) := ⟨fun _ _ h ↦ Nat.cast_injective
    (R := ResidueField U) (by rw [← map_natCast f, ← map_natCast f, h])⟩
  have hτ' : down E τ ∈ (W).inertiaSubgroup K := by
    change residueAction K U τ = 1 at hτ
    change residueAction K W (down E τ) = 1
    rw [RingEquiv.ext_iff] at hτ ⊢
    exact fun z ↦ f.injective ((down_residue E τ z).trans (hτ _))
  let t : (W).inertiaSubgroup K := ⟨down E τ, hτ'⟩
  have ht : t ^ m = 1 := Subtype.ext (Subtype.ext hm)
  have hr (z : ResidueField W) (hz : z ^ m = 1) :
      residueAction K W (down E g) z = z ^ a := by
    apply f.injective
    rw [map_pow]
    exact (down_residue E g z).trans (ha _ (by rw [← map_pow, hz, map_one]))
  have he := finite_inertia_conjugation (down E g) t ht hr
  change AlgEquiv.restrictNormalHom E (g.val * τ.val * g.val⁻¹) =
    AlgEquiv.restrictNormalHom E (τ.val ^ a)
  rw [map_mul, map_mul, map_inv, map_pow]
  exact congrArg Subtype.val he

end Nyll.NeukirchUchida.Horizontal
