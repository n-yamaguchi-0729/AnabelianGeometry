/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelConstructibleScalar
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenericCharacters

/-! # Field operations on piecewise rational scalars -/

public section

namespace AlgebraicCurve.Constructible.Scalar

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
  {x : I → A →ₐ[K] K} {f g : I → K}

theorem coordinate (K : Type*) [Field K] : Scalar (line K) (fun t => t) :=
  (regular (line K) Polynomial.X).congr fun _ => Polynomial.aeval_X _

theorem mul (hf : Scalar x f) (hg : Scalar x g) : Scalar x (fun i => f i * g i) := by
  refine binary (· * ·) ?_ hf hg
  intro a b c d
  refine (fraction (a * c) (b * d)).congr ?_
  intro i
  rw [map_mul, map_mul, div_mul_div_comm]

theorem add (hf : Scalar x f) (hg : Scalar x g) : Scalar x (fun i => f i + g i) := by
  classical
  refine binary (· + ·) ?_ hf hg
  intro a b c d
  let u := a * d + b * c
  let v := b * d
  let h := fun i => if x i d = 0 then x i a / x i b else x i u / x i v
  have hh : Scalar x h :=
    branch (Family.zero d) (fraction a b) (fraction u v)
      (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_right hi)
  refine branch (Family.zero b) (fraction c d) hh ?_ ?_
  · intro i hi
    rw [hi, div_zero, zero_add]
  · intro i hi
    unfold h
    by_cases hd : x i d = 0
    · rw [ite_eq_left hd, hd, div_zero, add_zero]
    · rw [ite_eq_right hd, div_add_div _ _ hi hd]
      unfold u v
      rw [map_add, map_mul, map_mul, map_mul]

theorem neg (hf : Scalar x f) : Scalar x (fun i => -f i) :=
  ((const x (-1)).mul hf).congr fun _ => neg_one_mul _

theorem sub (hf : Scalar x f) (hg : Scalar x g) : Scalar x (fun i => f i - g i) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem div (hf : Scalar x f) (hg : Scalar x g) : Scalar x (fun i => f i / g i) :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

theorem equal (hf : Scalar x f) (hg : Scalar x g) : Family x (fun i => f i = g i) :=
  (hf.sub hg).zero.congr fun _ => sub_eq_zero

theorem pow (hf : Scalar x f) (n : ℕ) : Scalar x (fun i => f i ^ n) := by
  induction n with
  | zero => exact (const x 1).congr fun _ => (pow_zero _).symm
  | succ n ih => exact (ih.mul hf).congr fun _ => (pow_succ _ n).symm

theorem sum (s : Finset J) {u : J → I → K} (h : ∀ j ∈ s, Scalar x (u j)) :
    Scalar x (fun i => ∑ j ∈ s, u j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const x 0).congr fun _ => (Finset.sum_empty).symm
  | insert j s hj ih =>
    have h₁ := h j (Finset.mem_insert_self _ _)
    have h₂ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    refine (h₁.add h₂).congr ?_
    intro i
    change u j i + (∑ k ∈ s, u k i) = ∑ k ∈ insert j s, u k i
    rw [Finset.sum_insert hj]

end AlgebraicCurve.Constructible.Scalar
