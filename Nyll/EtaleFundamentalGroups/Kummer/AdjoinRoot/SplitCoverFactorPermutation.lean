/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Idempotents

/-! # Semilinear maps on the factors of a split finite cover -/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R] {I : Type v} [Finite I]

private theorem existsUnique_algHom_pi_eq_eval (f : (I → R) →ₐ[R] R) :
    ∃! i : I, f = Pi.evalAlgHom R (fun _ : I ↦ R) i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let d (i : I) : I → R := Pi.single i 1
  have hd : CompleteOrthogonalIdempotents d := CompleteOrthogonalIdempotents.single _
  have hf := hd.map f.toRingHom
  have hone : ∃ i, f (d i) = 1 := by
    by_contra! h
    have hzero (i : I) : f (d i) = 0 := ((hf.idem i).eq_zero_or_one).resolve_right (h i)
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ ↦ hzero i).symm.trans hf.complete)
  obtain ⟨i, hi⟩ := hone
  have heval : f = Pi.evalAlgHom R (fun _ : I ↦ R) i := by
    apply AlgHom.ext
    intro x
    change f x = x i
    have hmul : d i * x = algebraMap R (I → R) (x i) * d i := by
      funext j
      by_cases hij : i = j
      · subst j
        simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.algebraMap_apply,
            Algebra.algebraMap_self, RingHom.id_apply, mul_one, d]
      · simp only [Pi.mul_apply, ne_eq, hij, not_false_eq_true, Pi.single_eq_of_ne', zero_mul,
          Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_zero, d]
    calc
      f x = f (d i * x) := by rw [map_mul, hi, one_mul]
      _ = x i := by rw [hmul, map_mul, AlgHom.commutes, hi, mul_one]; rfl
  refine ⟨i, heval, fun j hj ↦ ?_⟩
  by_contra hij
  have hvalue := congrArg (fun f : (I → R) →ₐ[R] R ↦ f (d i)) hj
  exact one_ne_zero (hi.symm.trans (hvalue.trans (by simp only [Pi.evalAlgHom_apply, ne_eq, hij,
      not_false_eq_true, Pi.single_eq_of_ne, d])))

/-- A semilinear ring map between split finite algebras acts on each
target factor by the same coefficient automorphism and a uniquely
specified source factor. -/
theorem existsUnique_semilinear_pi_index {J : Type w} (τ : R ≃+* R)
    (f : (I → R) →+* (J → R))
    (hf : ∀ r j, f (algebraMap R (I → R) r) j = τ r) :
    ∃! v : J → I, ∀ x j, f x j = τ (x (v j)) := by
  classical
  let g (j : J) : (I → R) →ₐ[R] R :=
    { toRingHom := τ.symm.toRingHom.comp ((Pi.evalRingHom (fun _ : J ↦ R) j).comp f)
      commutes' := fun r ↦ by
        change τ.symm (f (algebraMap R (I → R) r) j) = r
        rw [hf, RingEquiv.symm_apply_apply] }
  let h (j : J) := existsUnique_algHom_pi_eq_eval (g j)
  let v (j : J) := Classical.choose (h j)
  have hv (j : J) : g j = Pi.evalAlgHom R (fun _ : I ↦ R) (v j) :=
    (Classical.choose_spec (h j)).1
  refine ⟨v, ?_, ?_⟩
  · intro x j
    have hj : τ.symm (f x j) = x (v j) := DFunLike.congr_fun (hv j) x
    exact (τ.symm_apply_eq.mp hj)
  · intro w hw
    funext j
    apply (Classical.choose_spec (h j)).2 (w j)
    apply AlgHom.ext
    intro x
    change τ.symm (f x j) = x (w j)
    rw [hw, RingEquiv.symm_apply_apply]

end EtaleFundamentalGroups.Kummer
