/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Matched
public import Nyll.NeukirchUchida.Valuation

/-!
# Producing a cofinal family of matched prolongations

Apply the supply of horizontal places on the first field, prolong each
of them, and pull back through the realizing isomorphism.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- Every valuation on the original field admits a prolongation to the
ambient field, with exact pullback. -/
theorem prolong (V : ValuationSubring K) :
    ∃ U : ValuationSubring A, U.comap (algebraMap K A) = V := by
  let f := (algebraMap K A).comp V.subtype
  obtain ⟨U, hi, hl⟩ := exists_factor_valuationRing f
  refine ⟨U, SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hi ⟨x, hx⟩⟩⟩
  by_contra h
  have hn : x⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (Or.inr h)
  let a : V := ⟨x⁻¹, V.nonunits_subset hn⟩
  have hx₀ : x ≠ 0 := fun he ↦ h (he ▸ V.zero_mem)
  apply (mem_maximalIdeal a).mp ((V.coe_mem_nonunits_iff (a := a)).mp hn)
  apply hl.map_nonunit
  refine IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext ?_)
  change algebraMap K A x⁻¹ * algebraMap K A x = 1
  rw [← map_mul, inv_mul_cancel₀ hx₀, map_one]

variable [IsGalois K A] [IsGalois L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)))

include he in
/-- Every chosen number field place lifts to a matched pair of places. -/
theorem matched_of_realization (V : ValuationSubring K) [NumberField (ResidueField V)] :
    ∃ P : Matched φ, P.U.comap (algebraMap K A) = V ∧ P.W = P.U.comap e.toRingHom := by
  obtain ⟨τ, hτ, _⟩ := existsUnique_baseEquiv φ e he
  obtain ⟨U, hu⟩ := prolong (A := A) V
  have hV : NumberField (ResidueField (U.comap (algebraMap K A))) := hu.symm ▸ inferInstance
  let W := U.comap e.toRingHom
  have hW : NumberField (ResidueField (W.comap (algebraMap L B))) := by
    unfold W
    rw [comap_place_algebraMap U τ e hτ, hu]
    exact numberField_of_map (ResidueField.map (V.comapHom τ.toRingHom))
  refine ⟨⟨U, W, ?_⟩, hu, rfl⟩
  intro g hg
  unfold W
  rw [← map_decompositionSubgroup U φ e he]
  exact ⟨g, hg, rfl⟩

include he in
/-- The matched family is cofinal for finite collections on both base fields. -/
theorem matched_filter_of_realization [CharZero K] [Algebra.EssFiniteType ℚ K] :
    ∃ 𝓕 : Filter (Matched φ), 𝓕.NeBot ∧
      (∀ x : K, ∀ᶠ P in 𝓕, algebraMap K A x ∈ P.U) ∧
      (∀ y : L, ∀ᶠ P in 𝓕, algebraMap L B y ∈ P.W) := by
  classical
  obtain ⟨τ, hτ, _⟩ := existsUnique_baseEquiv φ e he
  have hex (s : Finset K) :
      ∃ P : Matched φ, (s : Set K) ⊆ P.U.comap (algebraMap K A) ∧ P.W = P.U.comap e.toRingHom := by
    obtain ⟨V, hV, hs⟩ := exists_integral_numberField _ s.finite_toSet
    obtain ⟨P, rfl, hp⟩ := matched_of_realization φ e he V
    exact ⟨P, hs, hp⟩
  choose p hp hw using hex
  have hint (x : K) : ∀ᶠ s in atTop, algebraMap K A x ∈ (p s).U := by
    filter_upwards [eventually_ge_atTop ({x} : Finset K)] with s hs
    exact hp s (hs (Finset.mem_singleton_self _))
  refine ⟨map p atTop, inferInstance, fun x ↦ eventually_map.mpr (hint x),
    fun y ↦ eventually_map.mpr ?_⟩
  filter_upwards [hint (τ y)] with s hs
  rw [hw]
  exact show e (algebraMap L B y) ∈ (p s).U from (hτ y).symm ▸ hs

end Nyll.NeukirchUchida.Horizontal
