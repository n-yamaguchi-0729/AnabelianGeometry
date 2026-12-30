/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.EvenAt
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.EssentialFiniteness

/-!
# Even values at places with a discrete coarsening

The tests below consist of valuations with finitely generated residue
field and a discrete coarsening. This includes the places of a relative
curve and their refinements by suitable valuations of the residue field.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open AlgebraicCurve IsLocalRing ValuationSubring

variable {K F E : Type*} [Field K] [Field F] [Field E] [CharZero F]

/-- The square class has even value at valuations with a discrete coarsening
and a finitely generated residue field of characteristic zero. -/
def FlagEven (x : Fˣ) : Prop :=
  ∀ (V : ValuationSubring F) [CharZero (ResidueField V)]
    [Algebra.EssFiniteType ℚ (ResidueField V)],
    (∃ v : Place ℚ F, V ≤ v.toValuationSubring) → EvenAt V x

theorem FlagEven.div {x y : Fˣ} (hx : FlagEven x) (hy : FlagEven y) : FlagEven (x / y) :=
  fun V _ _ h ↦ (hx V h).div (hy V h)

theorem FlagEven.mul_sq {x : Fˣ} (hx : FlagEven x) (y : Fˣ) : FlagEven (x * y ^ 2) :=
  fun V _ _ h ↦ (hx V h).mul_sq y

omit [CharZero F] in
private theorem even_ord [Algebra K E] {x : Fˣ} (f : F →+* E) (v : Place K E)
    (hx : EvenAt (v.toValuationSubring.comap f) x) :
    Even (v.ord ((Units.map f.toMonoidHom x : Eˣ) : E)) := by
  let V := v.toValuationSubring
  let u := Units.map f.toMonoidHom x
  obtain ⟨y, hy⟩ := hx.map f V
  have hz : v.ord ((u * y ^ 2 : Eˣ) : E) = 0 :=
    v.ord_coe_unit (V.unitGroupMulEquiv ⟨_, hy⟩)
  rw [Units.val_mul, Units.val_pow_eq_pow_val, sq, v.ord_mul u.ne_zero
    (mul_ne_zero y.ne_zero y.ne_zero), v.ord_mul y.ne_zero y.ne_zero] at hz
  change Even (v.ord (u : E))
  exact ⟨-v.ord (y : E), by omega⟩

variable [CharZero K] [Algebra K F]

private def rationalPlace (v : Place K F) : Place ℚ F :=
  ⟨v.toValuationSubring, fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ K F]
    exact v.algebraMap_mem' _, v.ne_top', v.isPrincipalIdealRing'⟩

theorem FlagEven.ord [Algebra.EssFiniteType ℚ K] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E] [Algebra.IsIntegral F E]
    [∀ v : Place K F, FiniteDimensional K v.ResidueField]
    {x : Fˣ} (hx : FlagEven x) (v : Place K E) :
    Even (v.ord ((Units.map (algebraMap F E).toMonoidHom x : Eˣ) : E)) := by
  let w := v.restrict F
  have : CharZero w.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap K w.ResidueField).injective
  have : Algebra.EssFiniteType ℚ w.ResidueField :=
    Algebra.EssFiniteType.comp ℚ K w.ResidueField
  exact even_ord _ v (hx w.toValuationSubring ⟨rationalPlace w, le_rfl⟩)

theorem FlagEven.specialize (v : Place K F) [CharZero v.ResidueField] (x : Kˣ)
    (hx : FlagEven (Units.map (algebraMap K F).toMonoidHom x)) :
    FlagEven (Units.map (algebraMap K v.ResidueField).toMonoidHom x) := by
  intro W _ _ _
  let V := v.toValuationSubring
  obtain ⟨U, hU, he, e, _⟩ := exists_refinement V W
  have : CharZero (ResidueField U) := charZero_of_injective_ringHom e.symm.toRingHom.injective
  have : Algebra.EssFiniteType ℚ (ResidueField U) :=
    Algebra.EssFiniteType.of_surjective e.symm.toRingHom.toRatAlgHom e.symm.surjective
  let t := Units.map (algebraMap K v.toValuationSubring).toMonoidHom x
  exact EvenAt.residue U W hU he (V.unitGroupMulEquiv.symm t)
    (hx U ⟨rationalPlace v, hU⟩)

omit [CharZero F] [CharZero K] [Algebra K F] in
/-- A uniformizer of the coarsest place has value indivisible by all integers
greater than one, even after refining that place. -/
theorem indivisible_of_refinement {k L : Type*} [Field k] [Field L] [Algebra k L]
    (V : ValuationSubring L) (v : Place k L) (h : V ≤ v.toValuationSubring) :
    ∃ x : Lˣ, ∀ n : ℕ, 1 < n → ¬ ∃ a : Lˣ, x * a ^ n ∈ V.unitGroup := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have h₀ : t ≠ 0 := by rintro rfl; rw [v.ord_zero] at ht; exact zero_ne_one ht
  refine ⟨Units.mk0 t h₀, ?_⟩
  rintro n hn ⟨a, ha⟩
  have hz : v.ord ((Units.mk0 t h₀ * a ^ n : Lˣ) : L) = 0 :=
    v.ord_coe_unit (v.toValuationSubring.unitGroupMulEquiv
      ⟨_, unitGroup_le_unitGroup.mpr h ha⟩)
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, v.ord_mul h₀
    (pow_ne_zero _ a.ne_zero), ← zpow_natCast, v.ord_zpow, ht] at hz
  have hd : (n : ℤ) ∣ 1 := ⟨-v.ord (a : L), by rw [mul_neg]; omega⟩
  exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hn) (by exact_mod_cast hd)

end Nyll.NeukirchUchida.Horizontal
