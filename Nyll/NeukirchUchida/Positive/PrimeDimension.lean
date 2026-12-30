/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Perfection
public import Nyll.NeukirchUchida.Transcendental
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

/-! # Extending embeddings in equal finite transcendence degree -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K A D B : Type*} [Field K] [Field A] [Field D] [Field B]
    {d p : ℕ} (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l D]

/-- Passing to the prime field leaves finite transcendence degree
unchanged. -/
theorem trdeg_prime [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (hd : Algebra.trdeg k K = d) : Algebra.trdeg (ZMod p) K = d := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  let _ : Algebra (ZMod p) k := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have he := lift_trdeg_add_eq (ZMod p) k K
  rw [trdeg_eq_zero (R := ZMod p) (A := k), Cardinal.lift_zero, zero_add, hd,
    Cardinal.lift_natCast] at he
  exact Cardinal.lift_eq_natCast_iff.mp he.symm

variable [Algebra K A] [IsAlgClosure K A]

/-- Any embedding of a field of the same finite transcendence
degree over finite constants extends to an isomorphism of closures. -/
theorem extend_equal_dimension [Algebra D B] [IsAlgClosure D B] (hd : Algebra.trdeg k K = d)
    (he : Algebra.trdeg l D = d) (i : D →+* A) :
    ∃ e : B ≃+* A, ∀ x : D, e (algebraMap D B x) = i x := by
  obtain h₀ | ⟨p, hp, hc⟩ := CharP.exists' k
  · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact False.elim (not_finite k)
  let _ : Algebra D A := i.toAlgebra
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP D p := i.charP i.injective p
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let _ : Algebra (ZMod p) D := ZMod.algebra _ _
  let _ : Algebra (ZMod p) A := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) K A :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : IsScalarTower (ZMod p) D A :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have h := lift_trdeg_add_eq (ZMod p) K A
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, trdeg_prime (p := p) k hd,
    Cardinal.lift_natCast] at h
  have hA : Algebra.trdeg (ZMod p) A = d := Cardinal.lift_eq_natCast_iff.mp h.symm
  have h' := lift_trdeg_add_eq (ZMod p) D A
  rw [trdeg_prime (p := p) l he, hA, Cardinal.lift_natCast, Cardinal.lift_natCast] at h'
  have hD : Algebra.trdeg D A = 0 := Cardinal.lift_eq_zero.mp
    (Cardinal.eq_of_add_eq_add_left (h'.trans (add_zero _).symm) Cardinal.natCast_lt_aleph0)
  have : IsAlgClosure D A := ⟨IsAlgClosure.isAlgClosed K, trdeg_eq_zero_iff.mp hD⟩
  exact ⟨(IsAlgClosure.equiv D B A).toRingEquiv, (IsAlgClosure.equiv D B A).commutes⟩

/-- Extend a map of a finite level, with the original embedding
into the second closure given explicitly. -/
theorem extend_level_embedding {L : Type*} [Field L] [Algebra L B] [IsAlgClosure L B]
    [Algebra l L] [Algebra L D] [FiniteDimensional L D] [IsScalarTower l L D]
    (hd : Algebra.trdeg k K = d) (he : Algebra.trdeg l L = d)
    (j : D →+* B) (hj : ∀ a : L, algebraMap L B a = j (algebraMap L D a)) (i : D →+* A) :
    ∃ e : B ≃+* A, ∀ x : D, e (j x) = i x := by
  let _ : Algebra D B := j.toAlgebra
  have : IsScalarTower L D B := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure D B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) D⟩
  have h := lift_trdeg_add_eq l L D
  rw [trdeg_eq_zero (R := L), Cardinal.lift_zero, add_zero, he, Cardinal.lift_natCast] at h
  exact extend_equal_dimension (B := B) k l hd (Cardinal.lift_eq_natCast_iff.mp h.symm) i

/-- An embedding between the two algebraic closures is automatically
surjective in equal finite transcendence degree. -/
theorem surjective_equal_dimension [Algebra D B] [IsAlgClosure D B]
    (hd : Algebra.trdeg k K = d) (he : Algebra.trdeg l D = d) (f : B →+* A) :
    Function.Surjective f := by
  obtain ⟨e, h⟩ := extend_equal_dimension (B := B) k l hd he (f.comp (algebraMap D B))
  let i : B →ₐ[D] B :=
    { __ := e.symm.toRingHom.comp f
      commutes' := fun x ↦ e.symm_apply_eq.mpr (h x).symm }
  intro a
  obtain ⟨b, hb⟩ := (Algebra.IsAlgebraic.algHom_bijective i).2 (e.symm a)
  exact ⟨b, e.symm.injective hb⟩

end Nyll.NeukirchUchida.Positive
