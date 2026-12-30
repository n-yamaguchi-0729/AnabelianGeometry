/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.TransportFlags
public import Nyll.NeukirchUchida.Horizontal.LevelIso
public import Nyll.NeukirchUchida.Cyclotomic.Transfer

/-!
# The absolute Galois group determines transcendence degree

A full flag gives the lower bound on the target dimension. Passing to a
finite level ensures that the fourth roots of unity are fixed. Applying
the same argument to the inverse proves equality.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IntermediateField Detection KummerMap Nyll.NeukirchUchida.Cyclotomic

universe u v

variable {K : Type u} {L : Type v} {A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include φ in
private theorem trdeg_lower [CharZero A] [CharZero B] {d : ℕ}
    (hd : Algebra.trdeg ℚ K = d) (h₄ : ∀ g : Gal(B/L), Fixes g 4) :
    d ≤ Algebra.trdeg ℚ L := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  let Ω := AlgebraicClosure ℚ
  let i := (IsAlgClosed.lift : Ω →ₐ[ℚ] A).toRingHom
  let j := (IsAlgClosed.lift : Ω →ₐ[ℚ] B).toRingHom
  cases d with
  | zero => simp only [Nat.cast_zero, zero_le]
  | succ d =>
    have hd₀ : Algebra.trdeg ℚ K ≠ 0 := by
      rw [hd]
      exact Nat.cast_ne_zero.mpr d.succ_ne_zero
    obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.mp hd₀).transcendental
    have ht' := (transcendental_algebraMap_iff (algebraMap K A).injective).mpr ht
    obtain ⟨_, U, hu, _⟩ := (eventually_full_flags K hd ht' Set.finite_empty).exists
    exact hu.le_trdeg i j φ h₄

include φ in
/-- The lower bound uses only transport of dyadic inertia on full flags. -/
theorem trdeg_le_of_iso {d : ℕ} (hd : Algebra.trdeg ℚ K = d) : d ≤ Algebra.trdeg ℚ L := by
  let H := (rootStabilizer L B 4).comap φ.toMulEquiv.toMonoidHom φ.continuous
  let F := fixedField H.toSubgroup
  let D := imageFixedField φ H
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : FiniteDimensional L D := finiteDimensional_fixedField_of_isOpen _ (target φ H).isOpen
  obtain ⟨_, hf, hF⟩ := finiteExtension_trdeg K F
  obtain ⟨_, he, hD⟩ := finiteExtension_trdeg L D
  have hF' : Algebra.trdeg ℚ F = d := by
    simpa only [hd, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using hF
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : IsAlgClosure F A := ⟨IsAlgClosure.isAlgClosed K,
    Algebra.IsAlgebraic.tower_top (K := K) F⟩
  have : IsAlgClosure D B := ⟨IsAlgClosure.isAlgClosed L,
    Algebra.IsAlgebraic.tower_top (K := L) D⟩
  have h₄ (g : Gal(B/D)) : Fixes g 4 := by
    intro z hz
    have hw : z ∈ D := by
      rw [show D = fixedField (target φ H).toSubgroup from rfl, mem_fixedField_iff]
      rintro _ ⟨t, ht, rfl⟩
      exact mem_rootStabilizer.mp (show φ t ∈ rootStabilizer L B 4 from ht) z hz
    exact g.commutes (⟨z, hw⟩ : D)
  have ht := Cardinal.lift_le.mpr (trdeg_lower (levelIso φ H) hF' h₄)
  rw [hD] at ht
  simpa only [Cardinal.lift_natCast, Cardinal.natCast_le_lift_iff] using ht

include φ in
/-- Transcendence degree is an invariant of the topological absolute Galois group. -/
theorem trdeg_eq_of_iso :
    Cardinal.lift.{v} (Algebra.trdeg ℚ K) = Cardinal.lift.{u} (Algebra.trdeg ℚ L) := by
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ K)
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ L)
  have h := trdeg_le_of_iso φ hd
  have h' := trdeg_le_of_iso φ.symm he
  rw [hd, he, Cardinal.lift_natCast, Cardinal.lift_natCast]
  rw [he, Nat.cast_le] at h
  rw [hd, Nat.cast_le] at h'
  exact congrArg Nat.cast (le_antisymm h h')

end Nyll.NeukirchUchida.Horizontal
