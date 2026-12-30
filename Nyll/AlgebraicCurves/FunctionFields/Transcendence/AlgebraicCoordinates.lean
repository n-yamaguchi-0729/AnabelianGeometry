/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Independent coordinates algebraic over a subfield -/

public section

namespace AlgebraicCurve

universe w z

/-- If every member of a finite independent family is algebraic over
an intermediate field, the field must have dimension at least the
size of the family. The ambient fields may have different universes. -/
theorem dimension_of_algebraic_coordinates {k : Type*} {C : Type w} {D : Type z}
    [Field k] [Field C] [Field D] [Algebra k C] [Algebra k D] [Algebra C D]
    [IsScalarTower k C D] {d : ℕ} {x : Fin d → D}
    (h : AlgebraicIndependent k x) (ha : ∀ i, IsAlgebraic C (x i)) :
    d ≤ Algebra.trdeg k C := by
  let E := algebraicClosure C D
  let y (i) : E := ⟨x i, mem_algebraicClosure_iff.mpr (ha i)⟩
  have : IsScalarTower k E D := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k C E, ← IsScalarTower.algebraMap_apply C E D,
      IsScalarTower.algebraMap_apply k C D]
  have hi : AlgebraicIndependent k y :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E D) h
  have h₁ : (d : Cardinal) ≤ Algebra.trdeg k E := by
    simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
      using hi.lift_cardinalMk_le_trdeg
  have h₂ := Cardinal.lift_le.{w}.mpr h₁
  rw [← lift_trdeg_add_eq k C E, trdeg_eq_zero (R := C), Cardinal.lift_zero, add_zero] at h₂
  apply Cardinal.lift_le.{z}.mp
  simpa only [Cardinal.lift_natCast] using h₂

end AlgebraicCurve
