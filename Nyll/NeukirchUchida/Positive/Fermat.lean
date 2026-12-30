/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Minors
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Ring

/-! # Finiteness of primitive points on a Fermat curve -/

public section

namespace Nyll.NeukirchUchida.Positive

open Module
namespace Fermat

variable {ι : Type*} {k F : Type*} [Field k] [Field F] [Algebra k F]

variable {g : ι → F} {q : ℕ}

/-- A homogeneous triple of size `n` is replaced by one of size at most
`2 (n / q + C)`. Cramer's rule uses two rows of coordinates. -/
theorem contraction [Fintype ι] {A J : Type*} [Field A] [Algebra F A]
    (b : Basis J F A) (σ : F →+* A)
    (hr : ∀ a : F, σ (a ^ q) = algebraMap F A a)
    {C : ℕ} {d : F} (hd : d ≠ 0)
    (hc : ∀ n, ∀ x ∈ box k g n, ∀ i, d * b.coord i (σ x) ∈ box k g (n / q + C))
    {x y : F} (h : x ^ (q + 1) + y ^ (q + 1) = 1)
    (hp : ¬ ∃ u v : F, u ^ q = x ∧ v ^ q = y)
    {n : ℕ} {z : F} (hz : z ≠ 0)
    (hz' : z ∈ box k g n) (hx : z * x ∈ box k g n) (hy : z * y ∈ box k g n) :
    ∃ t ≠ (0 : F), t ∈ box k g (2 * (n / q + C)) ∧
      t * x ∈ box k g (2 * (n / q + C)) ∧ t * y ∈ box k g (2 * (n / q + C)) := by
  let X := fun i ↦ d * b.coord i (σ (z * x))
  let Y := fun i ↦ d * b.coord i (σ (z * y))
  let Z := fun i ↦ d * b.coord i (σ z)
  obtain ⟨he, i, j, ht⟩ := minor b hr hd hz h hp
  have e (i : J) : x * X i + y * Y i = Z i := he i
  rw [two_mul]
  refine ⟨_, ht, Submodule.sub_mem _ (mul_mem (hc _ _ hx i) (hc _ _ hy j))
    (mul_mem (hc _ _ hx j) (hc _ _ hy i)), ?_, ?_⟩
  · have h₁ : (X i * Y j - X j * Y i) * x = Z i * Y j - Z j * Y i := by
      rw [← e i, ← e j]
      ring
    exact h₁.symm ▸ (Submodule.sub_mem _ (mul_mem (hc _ _ hz' i) (hc _ _ hy j))
      (mul_mem (hc _ _ hz' j) (hc _ _ hy i)))
  have h₂ : (X i * Y j - X j * Y i) * y = X i * Z j - X j * Z i := by
    rw [← e i, ← e j]
    ring
  exact h₂.symm ▸ (Submodule.sub_mem _ (mul_mem (hc _ _ hx i) (hc _ _ hz' j))
    (mul_mem (hc _ _ hx j) (hc _ _ hz' i)))

private theorem finite_primitive_of_root [Finite ι] [Finite k]
    (hg : IntermediateField.adjoin k (Set.range g) = ⊤)
    (hq : 4 ≤ q) {A : Type*} [Field A] [Algebra F A]
    (σ : F →+* A) (hr : ∀ a : F, σ (a ^ q) = algebraMap F A a) :
    {x : F | ∃ y, x ^ (q + 1) + y ^ (q + 1) = 1 ∧
      ¬ ∃ u v : F, u ^ q = x ∧ v ^ q = y}.Finite := by
  classical
  let := Fintype.ofFinite ι
  let b := Basis.ofVectorSpace F A
  obtain ⟨C, d, hd, hc⟩ := root_bound b σ hg (by omega : 0 < q) hr
  have hf := finite_box k g (4 * C)
  apply (hf.image2 (· / ·) hf).subset
  rintro x ⟨y, h, hp⟩
  have hs : ∃ n, ∃ z ≠ (0 : F), z ∈ box k g n ∧ z * x ∈ box k g n ∧ z * y ∈ box k g n := by
    obtain ⟨n, z, hz, hz', he⟩ := denominators hg (Set.toFinite ({x, y} : Set F))
    exact ⟨n, z, hz, hz', he x (Or.inl rfl), he y (Or.inr rfl)⟩
  obtain ⟨z, hz, hz', hx, hy⟩ := Nat.find_spec hs
  have hle := Nat.find_min' hs (contraction b σ hr hd hc h hp hz hz' hx hy)
  have hv : Nat.find hs / q ≤ Nat.find hs / 4 := Nat.div_le_div_left hq (by decide)
  have hm := box_mono k g (show Nat.find hs ≤ 4 * C by omega)
  exact ⟨_, hm hx, _, hm hz', mul_div_cancel_left₀ _ hz⟩

/-- Over a field of finite type over a finite field, all but finitely many
points of the Fermat curve of exponent `p² + 1` are obtained by applying
the square of Frobenius to another rational point. -/
theorem finite_primitive (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
    {x : F | ∃ y, x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) = 1 ∧
      ¬ ∃ u v : F, u ^ (p ^ 2) = x ∧ v ^ (p ^ 2) = y}.Finite := by
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k F
  have hg : IntermediateField.adjoin k (Set.range (Subtype.val : s → F)) = ⊤ := by
    rw [Subtype.range_coe]
    exact hs
  have hq : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
  let e := iterateFrobeniusEquiv (AlgebraicClosure F) p 2
  apply finite_primitive_of_root hg hq (e.symm.toRingHom.comp (algebraMap F _))
  intro a
  apply e.symm_apply_eq.mpr
  rw [map_pow]
  rfl

end Fermat

end Nyll.NeukirchUchida.Positive
