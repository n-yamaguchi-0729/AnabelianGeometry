/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.GermDescent
public import Nyll.NeukirchUchida.KummerMap.Relation

/-! # A single identification of closures respecting all finite levels -/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- A field isomorphism taking elements fixed by the image of each open
subgroup to elements fixed by that subgroup. -/
def PreservesLevels (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A) : Prop :=
  ∀ (H : OpenSubgroup Gal(A/K)) (b : B), b ∈ imageFixedField φ H → e b ∈ fixedField H.toSubgroup

private theorem trdeg_algebraic (K A : Type*) [Field K] [Field A] [Algebra K A]
    [CharZero K] [CharZero A] [Algebra.IsAlgebraic K A] {n : ℕ}
    (h : Algebra.trdeg ℚ K = n) : Algebra.trdeg ℚ A = n := by
  have he := lift_trdeg_add_eq ℚ K A
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, h, Cardinal.lift_natCast] at he
  exact Cardinal.lift_eq_natCast_iff.mp he.symm

variable [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    {X : Type*} [Field X] {d : ℕ}

/-- One pair of embeddings and degree bounds at all finite levels suffice.
No choice of isomorphisms at the separate levels is needed. -/
theorem preservesLevels_of_bounds (f : A →+* X) (j : B →+* X)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) (hd' : Algebra.trdeg ℚ L = ↑(d + 1))
    (hb : ∀ H : OpenSubgroup Gal(A/K),
      letI := f.toAlgebra
      DegreeBounds (fixedField H.toSubgroup) (j.comp (algebraMap (imageFixedField φ H) B))) :
    ∃ e : B ≃+* A, PreservesLevels φ e := by
  let := f.toAlgebra
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : FinTrdeg ℚ A := FinTrdeg.trans ℚ K A
  have hA := trdeg_algebraic K A hd
  have hB := trdeg_algebraic L B hd'
  have hi (b : B) : IsIntegral A (j b) := by
    obtain ⟨J, hJ⟩ := exists_open_fixedField L ({b} : Set B)
    let H := target φ.symm J
    have hmem : b ∈ imageFixedField φ H := by
      rw [show imageFixedField φ H = fixedField J.toSubgroup from
        imageFixedField_target (φ := φ.symm)]
      exact hJ rfl
    let F := fixedField H.toSubgroup
    exact DegreeBounds.integral F (hb H) ⟨b, hmem⟩
  obtain ⟨e, he⟩ := equivalence_of_integral j
    (by rw [hA, hB, Cardinal.toNat_natCast, Cardinal.toNat_natCast]) hi
  refine ⟨e, fun H b hb' ↦ ?_⟩
  let F := fixedField H.toSubgroup
  let D := imageFixedField φ H
  have : FiniteDimensional K F := finiteDimensional_fixedField_of_isOpen _ H.isOpen
  have : FiniteDimensional L D := finiteDimensional_fixedField_of_isOpen _ (target φ H).isOpen
  have := Algebra.EssFiniteType.comp ℚ K F
  have := Algebra.EssFiniteType.comp ℚ L D
  have hF := trdeg_algebraic K F hd
  have hD := trdeg_algebraic L D hd'
  let := (e.toRingHom.comp (algebraMap D B)).toAlgebra
  have : Algebra.IsAlgebraic F A := Algebra.IsAlgebraic.tower_top (K := K) F
  have : Algebra.IsAlgebraic D A := algebraic_of_trdeg_le D A
    (by rw [hA, hD, Cardinal.toNat_natCast, Cardinal.toNat_natCast])
  have hb'' : DegreeBounds F ((algebraMap A X).comp (algebraMap D A)) := by
    rw [show (algebraMap A X).comp (algebraMap D A) = j.comp (algebraMap D B) from
      RingHom.ext fun y ↦ he y]
    exact hb H
  obtain ⟨a, ha⟩ := DegreeBounds.descent F hb''
    (by rw [hF]; exact Nat.cast_ne_zero.mpr d.succ_ne_zero)
    (by rw [hD]; exact Nat.cast_ne_zero.mpr d.succ_ne_zero) ⟨b, hb'⟩
  exact (show (a : A) = e b from ha) ▸ a.property

end Nyll.NeukirchUchida.Horizontal
