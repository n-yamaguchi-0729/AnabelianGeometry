/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.FiniteSpan
public import Nyll.NeukirchUchida.Horizontal.Weight

/-!
# Integral linear forms from pairs of specializations

A place at which a group of functions reduces to units gives an integral
linear form on the group. Subtracting these forms with weights given by
the residue degrees removes the unknown contribution from constants.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open Module IsLocalRing KummerMap

variable {D K : Type*} [Field D] [Field K]
    (q : ∀ n : ℕ, n ≠ 0 → Dˣ →* Classes n K) (x : Dˣ)
    (M : Submodule ℤ (Additive Kˣ))

/-- A compatible specialization at which the source element and all
functions in a subgroup of the target reduce to units. -/
structure UnitTest where
  /-- The two places and comparison on residue fields. -/
  P : PlacePair D K
  /-- A compatible comparison of the Kummer classes. -/
  compatible : P.Compatible q
  /-- The integral source element. -/
  a : P.V
  /-- It lifts the prescribed value. -/
  ha : (a : D) = x
  /-- The source reduces to a unit. -/
  hu : IsUnit a
  /-- The integral target elements. -/
  b : M → P.W
  /-- They lift the prescribed elements. -/
  hb : ∀ y, (b y : K) = y.val.toMul
  /-- The target functions reduce to units. -/
  hv : ∀ y, IsUnit (b y)

namespace UnitTest

variable {q x M} (T : UnitTest q x M)

/-- Integral linear form on the subgroup of functions. -/
def order : M →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap
  { toFun y := normOrder (residue T.P.W (T.b y))
    map_zero' := by
      have h : T.b 0 = 1 := Subtype.ext (T.hb 0)
      rw [h, map_one, normOrder, map_one, padicValRat.one]
    map_add' u v := by
      have h : T.b (u + v) = T.b u * T.b v := by
        apply Subtype.ext
        change (T.b (u + v) : K) = (T.b u : K) * (T.b v : K)
        rw [T.hb, T.hb, T.hb]
        rfl
      rw [h, map_mul, normOrder_mul ((residue_ne_zero_iff_isUnit _).mpr (T.hv u))
        ((residue_ne_zero_iff_isUnit _).mpr (T.hv v))] }

/-- Degree of the target residue field. -/
def degree : ℤ := finrank ℚ (ResidueField T.P.W)

/-- The integer determined by the source representative. -/
def value : ℤ := normOrder (T.P.r (residue T.P.V T.a))

theorem degree_ne_zero : T.degree ≠ 0 := Int.natCast_ne_zero.mpr finrank_pos.ne'

theorem order_two_pow (y : M) (k : ℕ) (h : residue T.P.W (T.b y) = 2 ^ k) :
    T.order y = T.degree * k := by
  change normOrder (residue T.P.W (T.b y)) = _
  rw [h, normOrder_two_pow]
  rfl

variable [CharZero K]

local notation "C" => algebraicClosure ℚ K
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap C K))

private theorem congr_constant [NumberField C] (y : M) (c : Cˣ) (n : ℕ) (hn : n ≠ 0)
    (he : q n hn x = classOf n (ι c * y.val.toMul)) :
    (n : ℤ) ∣ (finrank ℚ C : ℤ) * (T.value - T.order y) - T.degree * normOrder (c : C) := by
  let f := (algebraMap C K).codRestrict T.P.W (algebraic_mem (algebraMap C K) T.P.W)
  have hb : ((f c * T.b y : T.P.W) : K) = (ι c * y.val.toMul : Kˣ) := by
    rw [Units.val_mul, ← T.hb]
    rfl
  have hu := (c.isUnit.map f).mul (T.hv y)
  have he' := T.compatible x _ _ _ T.ha hb T.hu hu n hn he
  have ha₀ := (map_ne_zero T.P.r).mpr ((residue_ne_zero_iff_isUnit _).mpr T.hu)
  have hd := normOrder_congr ha₀ ((residue_ne_zero_iff_isUnit _).mpr hu) he'
  rw [map_mul, normOrder_mul ((residue_ne_zero_iff_isUnit _).mpr (c.isUnit.map f))
    ((residue_ne_zero_iff_isUnit _).mpr (T.hv y))] at hd
  have hc := normOrder_map ((residue T.P.W).comp f) (c : C)
  unfold degree value
  rw [← hc, ← mul_sub]
  exact dvd_mul_of_dvd_right (by rw [sub_sub, add_comm]; exact hd) _

/-- Comparing two places removes the constant in a representative of a
power class. The resulting test depends only on the geometric part. -/
theorem compare [NumberField C] (S : UnitTest q x M) (y : M) (c : Cˣ)
    (n : ℕ) (hn : n ≠ 0) (he : q n hn x = classOf n (ι c * y.val.toMul)) :
    (n : ℤ) ∣ (finrank ℚ C : ℤ) * (S.degree * T.value - T.degree * S.value) -
      (finrank ℚ C : ℤ) * (S.degree * T.order y - T.degree * S.order y) := by
  have h := dvd_sub (dvd_mul_of_dvd_right (T.congr_constant y c n hn he) S.degree)
    (dvd_mul_of_dvd_right (S.congr_constant y c n hn he) T.degree)
  convert h using 1
  ring

end UnitTest

end Nyll.NeukirchUchida.Horizontal
