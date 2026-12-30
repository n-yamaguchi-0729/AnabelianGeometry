/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Nyll.NeukirchUchida.Conjugation

/-!
# Transport of decomposition and inertia at a chosen place

Pulling back a valuation ring along the realizing isomorphism identifies both
subgroups inside the two Galois groups, with no restriction on the value group.
-/

public section

namespace Nyll.NeukirchUchida

open ValuationSubring IsLocalRing
open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] (V : ValuationSubring A)

/-- Pullback commutes with restriction of the place to the base field. -/
theorem comap_place_algebraMap (τ : L ≃+* K) (e : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    (V.comap e.toRingHom).comap (algebraMap L B) =
      (V.comap (algebraMap K A)).comap τ.toRingHom := by
  ext x
  exact iff_of_eq (congrArg (· ∈ V) (he x))

private theorem mem_decomposition_iff (g : Gal(A/K)) :
    g ∈ V.decompositionSubgroup K ↔ ∀ x : A, g x ∈ V ↔ x ∈ V := by
  rw [← Subgroup.inv_mem_iff, decompositionSubgroup, MulAction.mem_stabilizer_iff,
    SetLike.ext_iff]
  exact forall_congr' fun _ ↦ iff_congr mem_inv_pointwise_smul_iff Iff.rfl

private theorem mem_inertia_iff (g : Gal(A/K)) :
    g ∈ (V.inertiaSubgroup K).map (V.decompositionSubgroup K).subtype ↔
      g ∈ V.decompositionSubgroup K ∧ ∀ x ∈ V, g x - x ∈ V.nonunits := by
  have aux (σ : V.decompositionSubgroup K) : σ ∈ V.inertiaSubgroup K ↔
      ∀ x ∈ V, σ.val x - x ∈ V.nonunits := by
    rw [inertiaSubgroup, MonoidHom.mem_ker, RingEquiv.ext_iff, residue_surjective.forall]
    change (∀ x : V, residue V (σ • x) = residue V x) ↔ _
    rw [Subtype.forall]
    refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← coe_mem_nonunits_iff]
    rfl
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ.property, (aux σ).mp hσ⟩
  · rintro ⟨hg, hx⟩
    exact ⟨⟨g, hg⟩, (aux _).mpr hx, rfl⟩

variable (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)
    (h : ∀ g : Gal(A/K), ∀ x : B, φ g x = e.symm (g (e x)))

include h

/-- The isomorphism carries the decomposition group onto that at the pulled-back place. -/
theorem map_decompositionSubgroup :
    (V.decompositionSubgroup K).map φ.toMulEquiv.toMonoidHom =
      (V.comap e.toRingHom).decompositionSubgroup L := by
  rw [SetLike.ext_iff, φ.surjective.forall]
  intro g
  erw [Subgroup.mem_map_iff_mem (f := φ.toMulEquiv.toMonoidHom) φ.injective,
    mem_decomposition_iff, mem_decomposition_iff, e.surjective.forall]
  simp only [mem_comap, RingEquiv.coe_toRingHom, h,
    RingEquiv.apply_symm_apply]

/-- The same isomorphism carries inertia onto inertia, viewed inside the ambient groups. -/
theorem map_inertiaSubgroup :
    ((V.inertiaSubgroup K).map (V.decompositionSubgroup K).subtype).map
      φ.toMulEquiv.toMonoidHom =
    ((V.comap e.toRingHom).inertiaSubgroup L).map
      ((V.comap e.toRingHom).decompositionSubgroup L).subtype := by
  rw [SetLike.ext_iff, φ.surjective.forall]
  intro g
  erw [Subgroup.mem_map_iff_mem (f := φ.toMulEquiv.toMonoidHom) φ.injective,
    mem_inertia_iff, mem_inertia_iff, ← map_decompositionSubgroup V φ e h,
    Subgroup.mem_map_iff_mem (f := φ.toMulEquiv.toMonoidHom) φ.injective, e.surjective.forall]
  simp only [mem_nonunits_iff_or, mem_comap,
    RingEquiv.coe_toRingHom, ← e.map_eq_zero_iff,
    map_inv₀, map_sub, h, RingEquiv.apply_symm_apply]

end Nyll.NeukirchUchida
