/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Nyll.SchemeTheory.RingTheory.Henselian.HenselianUnitRoots

/-! # Primitive scalings over a strictly Henselian base -/

public section

namespace EtaleFundamentalGroups.Kummer

/-- The full scaling group of a prime-to-residue-characteristic root
chart has a primitive element over the actual strictly Henselian base.
The element is produced by correcting a lift of a primitive residue root
by a unit congruent to one. -/
theorem exists_primitiveRoot_of_henselianLocal_of_isUnit_natCast
    (R : Type*) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] (n : ℕ) (hn : IsUnit (n : R)) :
    ∃ ζ : rootsOfUnity n R, IsPrimitiveRoot (ζ.val : R) n := by
  let k := IsLocalRing.ResidueField R
  let r : R →+* k := IsLocalRing.residue R
  let m := IsLocalRing.maximalIdeal R
  have hn' : (n : k) ≠ 0 := by simpa only [map_natCast] using (hn.map r).ne_zero
  let : NeZero (n : k) := ⟨hn'⟩
  let : NeZero n := NeZero.of_neZero_natCast k
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective z
  have hx' : r x = z := hx
  obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
    (hx'.symm ▸ hz.ne_zero (NeZero.ne n))
  have huRed : r (u : R) = z := (congrArg r hu).trans hx'
  have hPow : ((u ^ n : Rˣ) : R) - 1 ∈ m := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    change r (((u ^ n : Rˣ) : R) - 1) = 0
    rw [Units.val_pow_eq_pow_val, map_sub, map_pow, huRed, hz.pow_eq_one, map_one, sub_self]
  obtain ⟨v, hv, hvr⟩ :=
    HenselianLocalRing.units_pow_root_of_sub_one_mem R m le_rfl n hn (u ^ n) hPow
  have hvRed : r (v : R) = 1 := by
    have h := (IsLocalRing.residue_eq_zero_iff _).mpr hv
    change r ((v : R) - 1) = 0 at h
    rwa [map_sub, map_one, sub_eq_zero] at h
  let w := u * v⁻¹
  have hwPow : w ^ n = 1 := by
    change (u * v⁻¹) ^ n = _
    rw [mul_pow, inv_pow, hvr, mul_inv_cancel]
  have hwRed : r (w : R) = z := by
    have hwu : (w : R) * (v : R) = u :=
      congrArg Units.val (show w * v = u by simp [w])
    calc
      r (w : R) = r (w : R) * r (v : R) := by rw [hvRed, mul_one]
      _ = z := by rw [← map_mul, hwu, huRed]
  refine ⟨⟨w, (mem_rootsOfUnity n w).mpr hwPow⟩, ?_⟩
  refine ⟨congrArg Units.val hwPow, ?_⟩
  intro d hd
  have h := congrArg r hd
  rw [map_pow, map_one, hwRed] at h
  exact hz.dvd_of_pow_eq_one d h

end EtaleFundamentalGroups.Kummer
