/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Nyll.NeukirchUchida.Horizontal.Lift

/-!
# Comparing power classes at horizontal places

Both residue fields are number fields. When the original field has positive
transcendence degree this excludes the trivial place.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing KummerMap

/-- Two places together with an embedding of the number field residues. -/
structure PlacePair (D K : Type*) [Field D] [Field K] where
  /-- Source place. -/
  V : ValuationSubring D
  /-- Target place. -/
  W : ValuationSubring K
  /-- Comparison of the residue fields. -/
  r : ResidueField V →+* ResidueField W
  /-- The target residue is finite over the rationals. -/
  [numberField : NumberField (ResidueField W)]

attribute [instance] PlacePair.numberField

variable {D K : Type*} [Field D] [Field K]

/-- Any subfield of a number field is itself a number field. -/
theorem numberField_of_map [NumberField K] (f : D →+* K) : NumberField D := by
  have : CharZero D := ⟨fun _ _ h ↦ Nat.cast_injective (R := K)
    (by rw [← map_natCast f, ← map_natCast f, h])⟩
  exact { to_finiteDimensional :=
    FiniteDimensional.of_injective f.toRatAlgHom.toLinearMap f.injective }

instance (P : PlacePair D K) : NumberField (ResidueField P.V) := numberField_of_map P.r

/-- Number field residue excludes the trivial place in positive dimension. -/
theorem ne_top_of_numberField [CharZero K] (W : ValuationSubring K)
    [NumberField (ResidueField W)] (hK : Algebra.trdeg ℚ K ≠ 0) : W ≠ ⊤ := by
  rintro rfl
  let e : K ≃+* (⊤ : ValuationSubring K) := Subring.topEquiv.symm
  let f := (residue _).comp e.toRingHom
  have : NumberField K := numberField_of_map f
  exact hK trdeg_eq_zero

variable (q : ∀ n : ℕ, n ≠ 0 → Dˣ →* Classes n K)

/-- Each pair of unit representatives of corresponding classes must reduce
to corresponding classes at the same exponent. -/
def PlacePair.Compatible (P : PlacePair D K) : Prop :=
  ∀ (x : Dˣ) (y : Kˣ) (a : P.V) (b : P.W), (a : D) = x → (b : K) = y →
    IsUnit a → IsUnit b → ∀ n hn, q n hn x = classOf n y →
      ∃ z : ResidueField P.W, z ^ n = P.r (residue _ a) / residue _ b

variable {q}

/-- Comparison of power classes at every exponent implies equality in the residue field. -/
theorem PlacePair.Compatible.eq {P : PlacePair D K} (h : P.Compatible q)
    {x : Dˣ} {y : Kˣ} (he : ∀ n hn, q n hn x = classOf n y)
    {a : P.V} {b : P.W} (ha : (a : D) = x) (hb : (b : K) = y)
    (hu : IsUnit a) (hv : IsUnit b) : P.r (residue _ a) = residue _ b := by
  have ha₀ := (map_ne_zero P.r).mpr ((residue_ne_zero_iff_isUnit _).mpr hu)
  have hb₀ := (residue_ne_zero_iff_isUnit _).mpr hv
  exact (div_eq_one_iff_eq hb₀).mp (eq_one_of_powers_numberField (div_ne_zero ha₀ hb₀)
    fun n hn ↦ h x y a b ha hb hu hv n hn (he n hn))

/-- Pulling a place back along an embedding gives a comparison for each
individual power class, including arbitrary choices of its representative. -/
theorem compatible_comap (e : D →+* K)
    (he : ∀ (x : Dˣ) n hn, q n hn x = classOf n (Units.map e.toMonoidHom x))
    (W : ValuationSubring K) [NumberField (ResidueField W)] :
    ∃ P : PlacePair D K, P.V = W.comap e ∧ P.W = W ∧ P.Compatible q := by
  let V := W.comap e
  let f := W.comapHom e
  refine ⟨⟨V, W, ResidueField.map f⟩, rfl, rfl, ?_⟩
  intro x y a b ha hb _ hv n hn hxy
  obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp ((he x n hn).symm.trans hxy)
  obtain ⟨c, hc⟩ := hv.exists_right_inv
  have hi : (b : K)⁻¹ = (c : K) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hc)
  have hpow : (z : K) ^ n = ((f a * c : W) : K) := by
    rw [← Units.val_pow_eq_pow_val, show z ^ n = _ from hz, Units.val_div_eq_div_val,
      ← hb, div_eq_mul_inv, hi, Units.coe_map, ← ha]
    rfl
  obtain ⟨u, hu⟩ := residue_pow hn hpow
  refine ⟨u, ?_⟩
  change u ^ n = ResidueField.map f (residue V a) / residue W b
  rw [hu, map_mul, ResidueField.map_residue, div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right (show residue W b * residue W c = 1 by rw [← map_mul, hc, map_one])]

end Nyll.NeukirchUchida.Horizontal
