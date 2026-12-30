/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Bound
public import Mathlib.FieldTheory.Normal.Closure

/-! # A gonality bound for simultaneous square roots of translates -/

public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve IntermediateField Module

variable {ι k R : Type*} [Fintype ι] [Field k] [Field R] [Algebra k R] [CharZero k]

/-- On a curve admitting a map of degree `m` to the line, at most `8m`
distinct translates of a transcendental function are squares up to factors
in the coefficient field. The latter need not be algebraically closed. -/
theorem quadratic_translates {z s : R} (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R]
    (hs : Transcendental k s) {a : ι → k} (ha : Function.Injective a)
    (h : ∀ i, ∃ c : k, c ≠ 0 ∧ ∃ y : R,
      y ^ 2 = algebraMap k R c * (s - algebraMap k R (a i))) :
    Fintype.card ι ≤ 8 * finrank k⟮z⟯ R := by
  classical
  choose c hc y hy using h
  let F := k⟮s⟯
  let t : F := AdjoinSimple.gen k s
  have ht : Transcendental k t :=
    (transcendental_algebraMap_iff (algebraMap F R).injective).mp hs
  have hg : k⟮t⟯ = ⊤ := by
    apply map_injective F.val
    rw [adjoin_map, Set.image_singleton, IntermediateField.map_top, fieldRange_val]
    rfl
  have : FiniteDimensional F R := finiteDimensional_adjoin_of_transcendental z hs
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let A := AlgebraicClosure F
  let M := normalClosure F R A
  let lift (f : R →ₐ[F] A) : R →ₐ[F] M :=
    f.codRestrict M.toSubalgebra (fun x ↦ f.fieldRange_le_normalClosure ⟨x, rfl⟩)
  let e : R →ₐ[F] M := lift IsAlgClosed.lift
  have he (i) : e (y i) ^ 2 = algebraMap F M (algebraMap k F (c i) *
      (t - algebraMap k F (a i))) := by
    rw [← map_pow, hy, ← e.commutes, map_mul (algebraMap F R), map_sub,
      ← IsScalarTower.algebraMap_apply k F R, ← IsScalarTower.algebraMap_apply k F R]
    rfl
  let r : Radicals k F M ι := ⟨t, ht, hg, a, ha, c, hc, e ∘ y, he⟩
  exact bound_in_overfield (A := A) r y e (fun _ ↦ rfl)
    (fun f ↦ ⟨lift f, fun _ ↦ rfl⟩) hz

end Nyll.NeukirchUchida.Gonality
