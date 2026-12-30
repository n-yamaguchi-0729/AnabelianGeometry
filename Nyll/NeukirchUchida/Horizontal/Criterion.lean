/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Places
public import Nyll.NeukirchUchida.Specialization

/-!
# Recovering a field embedding from finite power classes

The input at a pair of places compares only classes modulo powers. Neither
a map of field elements nor a global multiplicative lift is part of the data.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing KummerMap

variable {D K : Type*} [Field D] [Field K] [CharZero K]
    (q : ∀ n : ℕ, n ≠ 0 → Dˣ →* Classes n K)

/-- Finite approximations with bounded specializations, and compatibility
of power classes at sufficiently many pairs of number field places. -/
def HasPlaces : Prop :=
  ∃ F : Filter (PlacePair D K), F.NeBot ∧
    (∀ x : D, ∀ᶠ P in F, x ∈ P.V) ∧ (∀ y : K, ∀ᶠ P in F, y ∈ P.W) ∧
    (∀ᶠ P in F, P.Compatible q) ∧
    ∀ x : Dˣ, BoundedLift F PlacePair.W (fun n hn ↦ q n hn x)

variable {q} [Algebra.EssFiniteType ℚ K]

private theorem eventually_unit {E ι : Type*} [Field E] {F : Filter ι} {V : ι → ValuationSubring E}
    (h : ∀ x : E, ∀ᶠ i in F, x ∈ V i) (x : Eˣ) :
    ∀ᶠ i in F, ∃ a : V i, (a : E) = x ∧ IsUnit a := by
  filter_upwards [h x, h (x : E)⁻¹] with i hi inv
  exact ⟨⟨x, hi⟩, rfl, (residue_ne_zero_iff_isUnit _).mp
    (residue_ne_zero (V := V i) ⟨x, hi⟩ x.ne_zero inv)⟩

/-- The class data determine actual elements, multiplicatively and with
exact compatibility under reduction. -/
theorem HasPlaces.units (h : HasPlaces q) :
    ∃ σ : Dˣ →* Kˣ, (∀ (x : Dˣ) n hn, q n hn x = classOf n (σ x)) ∧
    ∃ F : Filter (PlacePair D K), F.NeBot ∧ (∀ y : K, ∀ᶠ P in F, y ∈ P.W) ∧
      ∀ x : Dˣ, ∀ᶠ P in F, ∃ (a : P.V) (b : P.W),
        (a : D) = x ∧ (b : K) = σ x ∧ P.r (residue _ a) = residue _ b := by
  obtain ⟨F, hF, hV, hW, hc, hb⟩ := h
  obtain ⟨σ, hσ, _⟩ := existsUnique_units_of_bounded hW q hb
  refine ⟨σ, hσ, F, hF, hW, fun x ↦ ?_⟩
  filter_upwards [hc, eventually_unit hV x, eventually_unit hW (σ x)] with P hp ha hb
  obtain ⟨a, ha, hu⟩ := ha
  obtain ⟨b, hb, hv⟩ := hb
  exact ⟨a, b, ha, hb, hp.eq (hσ x) ha hb hu hv⟩

/-- Every field embedding admits these tests. The places are nontrivial
on either field of positive transcendence degree. -/
theorem hasPlaces_of_embedding (e : D →+* K)
    (he : ∀ (x : Dˣ) n hn, q n hn x = classOf n (Units.map e.toMonoidHom x)) :
    HasPlaces q := by
  classical
  have hex (s : Finset K) :
      ∃ P : PlacePair D K, (s : Set K) ⊆ P.W ∧ P.V = P.W.comap e ∧ P.Compatible q := by
    obtain ⟨W, hW, hs⟩ := exists_integral_numberField _ s.finite_toSet
    obtain ⟨P, hV, rfl, hc⟩ := compatible_comap e he W
    exact ⟨P, hs, hV, hc⟩
  choose P hW hV hc using hex
  have hint (y : K) : ∀ᶠ s in atTop, y ∈ (P s).W := by
    filter_upwards [eventually_ge_atTop ({y} : Finset K)] with s hs
    exact hW s (hs (Finset.mem_singleton_self _))
  refine ⟨map P atTop, inferInstance, fun x ↦ eventually_map.mpr ?_,
    fun y ↦ eventually_map.mpr (hint y), eventually_map.mpr (Eventually.of_forall hc),
    fun x ↦ boundedLift_of_rep (he x)⟩
  filter_upwards [hint (e x)] with s hs
  rw [hV]
  exact hs

/-- Existence and uniqueness of the field embedding follow from finite
approximations and the residue class tests. -/
theorem hasPlaces_iff :
    HasPlaces q ↔ ∃! e : D →+* K, ∀ (x : Dˣ) n hn, q n hn x =
      classOf n (Units.map e.toMonoidHom x) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he, _⟩ ↦ hasPlaces_of_embedding e he⟩
  obtain ⟨σ, hσ, F, hF, hint, hr⟩ := h.units
  obtain ⟨e, he, hu⟩ := existsUnique_ringHom_of_residues σ F
    PlacePair.V PlacePair.W PlacePair.r hr hint
  have he' (x : Dˣ) : Units.map e.toMonoidHom x = σ x := Units.ext (he x)
  refine ⟨e, fun x n hn ↦ by rw [he', hσ], fun g hg ↦ hu g fun x ↦ ?_⟩
  have h : Units.map g.toMonoidHom x = σ x :=
    units_ext fun n hn ↦ (hg x n hn).symm.trans (hσ x n hn)
  exact congrArg Units.val h

end Nyll.NeukirchUchida.Horizontal
