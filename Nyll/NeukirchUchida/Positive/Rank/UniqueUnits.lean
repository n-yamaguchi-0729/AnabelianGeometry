/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RankTransport
public import Nyll.NeukirchUchida.Positive.Rank.UnitRank
public import Nyll.NeukirchUchida.Positive.Rank.IntegralValues

/-! # Uniqueness of the transported valuation in maximal rank -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

universe u

variable {K A : Type u} {L B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- At this valuation the transported inertia fixes all prime radicals
of units. This condition uses only a single radical exponent. -/
def FixesUnitRadicals (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : ValuationSubring A)
    (ℓ : ℕ) (V : ValuationSubring L) : Prop :=
  ∀ x ∈ V.unitGroup, ∀ z : B, z ^ ℓ = algebraMap L B x →
    ∀ s ∈ U.inertiaSubgroup K, φ s.val z = z

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [IsAlgClosure L B] {U : ValuationSubring A}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {V W : ValuationSubring L}

/-- The unit-radical test is stable under taking the product of
two valuation unit groups. -/
theorem FixesUnitRadicals.sup (hv : FixesUnitRadicals φ U ℓ V) (hw : FixesUnitRadicals φ U ℓ W)
    {x : Lˣ} (hx : x ∈ V.unitGroup ⊔ W.unitGroup)
    {z : B} (hz : z ^ ℓ = algebraMap L B x)
    (s : U.decompositionSubgroup K) (hs : s ∈ U.inertiaSubgroup K) :
    φ s.val z = z := by
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hx
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L B a) hℓ.out.pos
  have ht₀ : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.out.ne_zero] at ht
    exact (map_ne_zero _).mpr a.ne_zero ht.symm
  have he : (z / t) ^ ℓ = algebraMap L B b := by
    rw [div_pow, hz, ht, Units.val_mul, map_mul,
      mul_div_cancel_left₀ _ ((map_ne_zero _).mpr a.ne_zero)]
  have h := hw b hb _ he s hs
  rw [map_div₀, hv a ha t ht s hs] at h
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact mul_right_cancel₀ (inv_ne_zero ht₀) h

variable [IsAlgClosure K A] {d : ℕ} {a : Fin d → Kˣ} {ζ : K} {ξ : L}

private theorem independent_on_sup
    [NeZero (ℓ : K)] (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (ha : IndependentValuesMod (U.comap (algebraMap K A)) ℓ a)
    (hv : FixesUnitRadicals φ U ℓ V) (hw : FixesUnitRadicals φ U ℓ W) :
    ∃ b : Fin d → Lˣ, ∀ e : Fin d → ℤ, (∏ i, b i ^ e i) ∈ V.unitGroup ⊔ W.unitGroup →
      ∀ i, (ℓ : ℤ) ∣ e i := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  obtain ⟨u, v, b, hu, hb, he⟩ := transport_monomials φ hζ hξ a
  refine ⟨b, fun e h ↦ ?_⟩
  have hf (s : U.decompositionSubgroup K) (hs : s ∈ U.inertiaSubgroup K) :
      s.val (∏ i, u i ^ e i) = ∏ i, u i ^ e i :=
    (he s.val e).mpr (hv.sup hw h (monomial_power hb e) s hs)
  obtain ⟨c, hc⟩ := unit_representative hζ (monomial_power hu e) hf
  exact ha e c hc

/-- A flag of full value rank admits at most one target valuation
satisfying the prime-radical test, even among valuations of arbitrary
order type and arbitrary residue field. -/
theorem FixesUnitRadicals.unique (l : Type*) [Field l] [Finite l] [Algebra l L]
    [NeZero (ℓ : K)] (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (ha : IndependentValuesMod (U.comap (algebraMap K A)) ℓ a)
    (hd : Algebra.trdeg l L ≤ d)
    (hv : FixesUnitRadicals φ U ℓ V) (hw : FixesUnitRadicals φ U ℓ W) : V = W := by
  obtain ⟨b, hb⟩ := independent_on_sup hζ hξ ha hv hw
  exact valuation_eq_of_unit_sup (x := b) l hℓ.out.one_lt hd hb

/-- The transported valuation again has finite residue field and
a free value group of the full rank. -/
theorem FixesUnitRadicals.full_rank (l : Type*) [Field l] [Finite l] [Algebra l L]
    [Algebra.EssFiniteType l L] [NeZero (ℓ : K)]
    (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (ha : IndependentValuesMod (U.comap (algebraMap K A)) ℓ a)
    (hd : Algebra.trdeg l L ≤ d) (hv : FixesUnitRadicals φ U ℓ V) :
    Finite (ResidueField V) ∧ Nonempty (Horizontal.ValueBasis V d) := by
  obtain ⟨b, hb⟩ := independent_on_sup hζ hξ ha hv hv
  have hi : Horizontal.ValueIndependent V b := by
    rw [sup_idem] at hb
    refine independent_mod_of_power_test (x := b) (S := V.unitGroup) hℓ.out.one_lt ?_ hb
    intro u n hn
    rwa [V.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow,
      pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero n hℓ.out.ne_zero)] at hn
  exact ⟨finite_residue_of_full_values l hi hd, full_value_basis l hi hd⟩

variable {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime] [CharP K p] [CharP L q]
    [Finite (ResidueField (U.comap (algebraMap K A)))]

/-- In maximal rank, the image of inertia singles out one target
valuation, without a prior choice of prolongation on the target. -/
theorem existsUnique_unit_valuation (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (l : Type*) [Field l] [Finite l] [Algebra l L]
    (ho : Odd ℓ) (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q)
    (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (ha : IndependentValuesMod (U.comap (algebraMap K A)) ℓ a)
    (hd : Algebra.trdeg l L ≤ d) :
    ∃! W : ValuationSubring L, FixesUnitRadicals φ U ℓ W := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have := neZero_cast K ((Nat.coprime_primes hp.out hℓ.out).mpr h₁.symm)
  obtain ⟨W, hw⟩ := transport_inertia_units (U := U) φ ho h₁ h₂
    (fixed_coordinates (A := B) hξ).2
  exact ⟨W, hw, fun _ h ↦ h.unique l hζ hξ ha hd hw⟩

end Nyll.NeukirchUchida.Positive
