/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Coordinates

/-!
# Changing coefficients and evaluating on the punctured line
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K L M R : Type*} [Field K] [Field L] [Field M] [CommRing R]

/-- Give a point with values in a ring by specifying the constants and coordinate. -/
def point (i : K →+* R) (t : R) (h : IsUnit (t * (t - 1))) : Base K →+* R :=
  IsLocalization.Away.lift (X * (X - 1) : K[X]) (g := eval₂RingHom i t) (by
    rw [map_mul, map_sub, map_one, coe_eval₂RingHom, eval₂_X]
    exact h)

theorem point_constants (i : K →+* R) (t : R) (h : IsUnit (t * (t - 1))) (a : K) :
    point i t h (constants X a) = i a := by
  change point i t h (res X (C a)) = _
  rw [point, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_C]

theorem point_X (i : K →+* R) (t : R) (h : IsUnit (t * (t - 1))) :
    point i t h (variableX X) = t := by
  rw [variableX, point, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_X]

theorem variableX_unit (K : Type*) [Field K] :
    IsUnit (variableX X * (variableX X - 1) : Base K) := by
  have h := invertible (X : K[X])
  rw [map_mul, map_sub, map_one] at h
  exact h

/-- Change coefficients and leave the geometric coordinate unchanged. -/
def onBase (σ : K →+* L) : Base K →+* Base L :=
  point ((constants X).comp σ) (variableX X) (variableX_unit L)

theorem onBase_constants (σ : K →+* L) (a : K) :
    onBase σ (constants X a) = constants X (σ a) :=
  point_constants _ _ _ _

theorem onBase_X (σ : K →+* L) : onBase σ (variableX X) = variableX X :=
  point_X _ _ _

theorem onBase_comp (σ : K →+* L) (τ : L →+* M) :
    (onBase τ).comp (onBase σ) = onBase (τ.comp σ) := by
  apply coords_ext
  · intro a
    rw [RingHom.comp_apply, onBase_constants, onBase_constants, onBase_constants,
      RingHom.comp_apply]
  · rw [RingHom.comp_apply, onBase_X, onBase_X, onBase_X]

/-- The rational point 2 is away from all three punctures. -/
def two (K : Type*) [Field K] [CharZero K] : Base K →+* K :=
  point (RingHom.id K) 2 (by rw [show (2 : K) - 1 = 1 by ring, mul_one]
                             exact isUnit_iff_ne_zero.mpr two_ne_zero)

theorem two_constants [CharZero K] (a : K) : two K (constants X a) = a :=
  point_constants _ _ _ _

theorem two_X [CharZero K] : two K (variableX X) = 2 :=
  point_X _ _ _

theorem two_natural [CharZero K] [CharZero L] (σ : K →+* L) :
    (two L).comp (onBase σ) = σ.comp (two K) := by
  apply coords_ext
  · intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, onBase_constants, two_constants, two_constants]
  · rw [RingHom.comp_apply, RingHom.comp_apply, onBase_X, two_X, two_X, map_ofNat]

end Nyll.ModuliOfCurves.Belyi
