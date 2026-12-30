/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DegreeDescent

/-!
# Descending the simultaneous specialization maps

A bound on the degree of each specialized element first makes the two
images algebraic over one another. Algebraic closedness then identifies
the ambient closures. The sharper degree bound determines the images
of the individual finite levels.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField Module

universe u v

section

variable (B : Type u) (A : Type v) [Field A] [Field B] [CharZero A] [CharZero B]
    [Algebra B A] [FinTrdeg ℚ A]

/-- The equality case of monotonicity of finite transcendence degree. -/
theorem algebraic_of_trdeg_le
    (h : (Algebra.trdeg ℚ A).toNat ≤ (Algebra.trdeg ℚ B).toNat) :
    Algebra.IsAlgebraic B A := by
  have he := lift_trdeg_add_eq ℚ B A
  have ht : Cardinal.lift.{u} (Algebra.trdeg ℚ A) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mpr (trdeg_lt_aleph0 ℚ A)
  rw [← he, Cardinal.add_lt_aleph0_iff, Cardinal.lift_lt_aleph0,
    Cardinal.lift_lt_aleph0] at ht
  have hn := congrArg Cardinal.toNat he
  rw [Cardinal.toNat_lift_add_lift ht.1 ht.2, Cardinal.toNat_lift] at hn
  apply trdeg_eq_zero_iff.mp
  have hz : (Algebra.trdeg B A).toNat = 0 := by omega
  exact (Cardinal.toNat_eq_zero.mp hz).resolve_right ht.2.not_ge

end

section

variable {A B X : Type*} [Field A] [Field B] [Field X] [CharZero A] [CharZero B]
    [IsAlgClosed A] [IsAlgClosed B] [FinTrdeg ℚ A] [Algebra A X]

omit [CharZero A] [CharZero B] [FinTrdeg ℚ A] [IsAlgClosed B] in
private theorem in_range_of_integral {z : X} (hz : IsIntegral A z) :
    z ∈ Set.range (algebraMap A X) := by
  have h := mem_algebraicClosure_iff'.mpr hz
  rw [(algebraicClosure A X).eq_bot_of_isAlgClosed_of_isAlgebraic] at h
  exact mem_bot.mp h

/-- Two embeddings into a third field identify the algebraically closed
fields if the second lies in the relative algebraic closure of the first
and its transcendence degree is no smaller. -/
theorem equivalence_of_integral (j : B →+* X)
    (h : (Algebra.trdeg ℚ A).toNat ≤ (Algebra.trdeg ℚ B).toNat)
    (hj : ∀ y, IsIntegral A (j y)) :
    ∃ e : B ≃+* A, ∀ y, algebraMap A X (e y) = j y := by
  let i := algebraMap A X
  have hs (y) : j y ∈ i.fieldRange := in_range_of_integral (hj y)
  let f := i.rangeRestrictFieldEquiv.symm.toRingHom.comp (j.codRestrict i.fieldRange hs)
  let : Algebra B A := f.toAlgebra
  have := algebraic_of_trdeg_le B A h
  have hf : Function.Bijective f := IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨RingEquiv.ofBijective f hf, fun y ↦
    i.rangeRestrictFieldEquiv_apply_symm_apply ⟨j y, hs y⟩⟩

end

variable (F : Type*) {D A X : Type*} [Field F] [CharZero F] [Field D] [Field A] [Field X]
    [Algebra F X]

/-- Every element satisfies the degree bound over each rational subfield of full
transcendence degree spanned by a transcendence basis. -/
def DegreeBounds (j : D →+* X) : Prop :=
  ∀ (s : Set F), IsTranscendenceBasis ℚ ((↑) : s → F) → ∀ y : D,
    IsIntegral (adjoin ℚ s) (j y) ∧
      finrank (adjoin ℚ s) (adjoin ℚ s)⟮j y⟯ ≤ finrank (adjoin ℚ s) F

variable [Algebra F A] [Algebra A X] [IsScalarTower F A X]

/-- Even a single rational subfield makes the specialized image algebraic. -/
theorem DegreeBounds.integral {j : D →+* X} (h : DegreeBounds F j) (y : D) :
    IsIntegral A (j y) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ F
  have : IsIntegral F (j y) := (h s hs y).1.tower_top
  exact this.tower_top

variable [CharZero D] [Algebra D A] [Algebra.EssFiniteType ℚ F]
    [Algebra.EssFiniteType ℚ D] [Algebra.IsAlgebraic F A] [Algebra.IsAlgebraic D A]

/-- The specialized degree bounds descend through an auxiliary field. -/
theorem DegreeBounds.descent
    (h : DegreeBounds F ((algebraMap A X).comp (algebraMap D A)))
    (hF : Algebra.trdeg ℚ F ≠ 0) (hD : Algebra.trdeg ℚ D ≠ 0) :
    ∀ y, algebraMap D A y ∈ Set.range (algebraMap F A) := by
  apply image_subset_of_degree F D A hF hD
  intro s hs y
  let R := adjoin ℚ s
  let f := IsScalarTower.toAlgHom R A X
  have hi : IsIntegral R (algebraMap D A y) :=
    (isIntegral_algHom_iff f f.injective).mp (h s hs y).1
  have hle : finrank R R⟮f (algebraMap D A y)⟯ ≤ finrank R F := (h s hs y).2
  rw [adjoin.finrank (hi.map f), minpoly.algHom_eq f f.injective] at hle
  rw [adjoin.finrank hi]
  exact hle

end Nyll.NeukirchUchida.Horizontal
