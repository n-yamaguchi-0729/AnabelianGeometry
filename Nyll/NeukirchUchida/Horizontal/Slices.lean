/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Prolongation

/-!
# Specialization of parameters in the algebraic closure

Finite sets of elements of either algebraic closure can be kept integral
while a chosen transcendental parameter reduces to any sufficiently large
power of two. These specializations give integral linear tests.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing IntermediateField ValuationSubring WithZero

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]

theorem nonunits_comap (U : ValuationSubring A) (f : K →+* A) (x : K) :
    x ∈ (U.comap f).nonunits ↔ f x ∈ U.nonunits := by
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

variable [Algebra K A] [Algebra L B] [CharZero K] [CharZero A]

/-- A number field place with full square rank at some finite level and a
discrete coarsening. The chosen finite level allows arbitrary algebraic
parameters in the specialization. -/
def FullFlag (K : Type*) [Field K] [Algebra K A] (U : ValuationSubring A) (d : ℕ) : Prop :=
  NumberField (ResidueField (U.comap (algebraMap K A))) ∧
    ∃ E : IntermediateField K A, FiniteDimensional K E ∧
      (∃ x : Fin d → Eˣ, SquareIndependent (U.comap (algebraMap E A)) x) ∧
      ∃ v : Valuation E ℤᵐ⁰, Function.Surjective v ∧
        U.comap (algebraMap E A) ≤ v.valuationSubring

/-- Simultaneous integrality and specialization for arbitrary parameters
and finite sets of elements of an algebraic extension. -/
theorem eventually_full_flags (K : Type*) [Field K] [CharZero K]
    [Algebra.EssFiniteType ℚ K] [Algebra K A] [Algebra.IsAlgebraic K A]
    {n : ℕ} (hd : Algebra.trdeg ℚ K = ↑(n + 1))
    {t : A} (ht : Transcendental ℚ t) {s : Set A} (hs : s.Finite) :
    ∀ᶠ k : ℕ in atTop, ∃ U : ValuationSubring A, FullFlag K U (n + 1) ∧
      t - 2 ^ k ∈ U.nonunits ∧ s ⊆ U := by
  let E := IntermediateField.adjoin K (insert t s)
  have : Finite (insert t s : Set A) := hs.insert t
  have : FiniteDimensional K E := inferInstanceAs (FiniteDimensional K
    (IntermediateField.adjoin K (insert t s)))
  obtain ⟨_, hfg, hdeg⟩ := finiteExtension_trdeg K E
  have hE : Algebra.trdeg ℚ E = ↑(n + 1) := by
    simpa only [hd, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using hdeg
  let u : E := ⟨t, subset_adjoin K _ (Set.mem_insert _ _)⟩
  have hu : Transcendental ℚ u :=
    (transcendental_algebraMap_iff (algebraMap E A).injective).mp ht
  let r := (Subtype.val : E → A) ⁻¹' (s \ {0})
  have hr : r.Finite := (hs.sdiff (t := {0})).preimage Subtype.val_injective.injOn
  have hr₀ : (0 : E) ∉ r := fun h ↦ h.2 rfl
  have hi : Function.Injective (fun n : ℕ ↦ (2 : ℚ) ^ n) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
  filter_upwards [(hi.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
      (eventually_numberField_flags hE hu hr hr₀)] with k hk
  obtain ⟨V, hV, hx, hco, hk, hv⟩ := hk
  obtain ⟨U, rfl⟩ := prolong (A := A) V
  let W := U.comap (algebraMap E A)
  refine ⟨U, ⟨?_, E, inferInstance, hx, hco⟩, ?_, fun x hx ↦ ?_⟩
  · have h := numberField_of_map (ResidueField.map (W.comapHom (algebraMap K E)))
    unfold W at h
    rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq K E A] at h
  · rw [nonunits_comap, map_sub, map_pow, map_ofNat, map_pow, map_ofNat] at hk
    exact hk
  · by_cases h : x = 0
    · exact h ▸ U.zero_mem
    let y : E := ⟨x, subset_adjoin K _ (Set.mem_insert_of_mem _ hx)⟩
    exact (W.valuation_le_one_iff y).mp (hv y ⟨hx, h⟩).le

/-- A prescribed transcendental parameter in an algebraic extension can be
specialized at number field places preserving any finite integrality test. -/
theorem eventually_prolonged_places (K : Type*) [Field K] [CharZero K]
    [Algebra.EssFiniteType ℚ K] [Algebra K A] [Algebra.IsAlgebraic K A]
    {t : A} (ht : Transcendental ℚ t) {s : Set A} (hs : s.Finite) :
    ∀ᶠ k : ℕ in atTop, ∃ U : ValuationSubring A, NumberField (ResidueField
      (U.comap (algebraMap K A))) ∧ t - 2 ^ k ∈ U.nonunits ∧ s ⊆ U := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ K)
  cases n with
  | zero =>
    have := trdeg_eq_zero_iff.mp (hn.trans Nat.cast_zero)
    have := Algebra.IsAlgebraic.trans ℚ K A
    exact (ht (Algebra.IsAlgebraic.isAlgebraic t)).elim
  | succ n =>
    filter_upwards [eventually_full_flags K hn ht hs] with k hk
    obtain ⟨U, hU, h⟩ := hk
    exact ⟨U, hU.1, h⟩

/-- Matched decomposition groups along enough specializations of each
parameter. The target value of the parameter is prescribed only on one
side of the Galois group isomorphism. -/
def HasSlices (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : Prop :=
  ∀ t : A, Transcendental ℚ t → ∀ s : Set A, s.Finite → ∀ u : Set B, u.Finite →
    ∀ᶠ k : ℕ in atTop, ∃ P : Matched φ, t - 2 ^ k ∈ P.U.nonunits ∧ s ⊆ P.U ∧ u ⊆ P.W

variable [IsGalois K A] [IsGalois L B] (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- A realization matches all these specializations. -/
theorem slices_of_realization [Algebra.EssFiniteType ℚ K] (e : B ≃+* A)
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) : HasSlices φ := by
  obtain ⟨τ, hτ, _⟩ := existsUnique_baseEquiv φ e he
  intro t ht s hs u hu
  filter_upwards [eventually_prolonged_places K ht (hs.union (hu.image e))] with k hk
  obtain ⟨U, hU, ht, h⟩ := hk
  let W := U.comap e.toRingHom
  have : NumberField (ResidueField (W.comap (algebraMap L B))) := by
    unfold W
    rw [comap_place_algebraMap U τ e hτ]
    exact numberField_of_map (ResidueField.map ((U.comap (algebraMap K A)).comapHom τ.toRingHom))
  refine ⟨⟨U, W, ?_⟩, ht, fun _ hx ↦ h (.inl hx), fun x hx ↦ h (.inr ⟨x, hx, rfl⟩)⟩
  intro g hg
  unfold W
  rw [← map_decompositionSubgroup U φ e he]
  exact ⟨g, hg, rfl⟩

end Nyll.NeukirchUchida.Horizontal
