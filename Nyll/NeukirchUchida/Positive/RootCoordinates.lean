/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Denominators
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Contraction of polynomial boxes under Frobenius roots -/

public section

namespace Nyll.NeukirchUchida.Positive

open Module
namespace Fermat

variable {ι : Type*} [Fintype ι] {k F : Type*} [Field k] [Field F] [Algebra k F]

variable {g : ι → F} {A : Type*} [Field A] [Algebra F A]
    {J : Type*} (b : Basis J F A) (σ : F →+* A)

private theorem finite_coordinates {s : Set F} (hs : s.Finite) :
    {a | ∃ x ∈ s, ∃ i, b.coord i (σ x) = a}.Finite := by
  have hc (x : F) : (Set.range fun i ↦ b.coord i (σ x)).Finite := by
    let r := b.repr (σ x)
    apply ((r.support.finite_toSet.image r).insert 0).subset
    rintro _ ⟨i, rfl⟩
    by_cases hi : r i = 0
    · exact Or.inl hi
    exact Or.inr ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩
  exact (hs.biUnion (fun x _ ↦ hc x)).subset fun _ ⟨x, hx, i, hi⟩ ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, i, hi⟩

private theorem split_monomial {q n : ℕ} (hq : 0 < q) (d : ι → ℕ)
    (hd : ∀ i, d i ≤ n) (g : ι → F) :
    ∃ a ∈ box k g (n / q), ∃ f : ι → Fin q,
      ∏ i, g i ^ d i = a ^ q * ∏ i, g i ^ (f i : ℕ) := by
  let e (i : ι) := d i / q
  let f (i : ι) : Fin q := ⟨d i % q, Nat.mod_lt _ hq⟩
  refine ⟨_, monomial k g (d := e) (fun i ↦ Nat.div_le_div_right (hd i)), f, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

/-- For coefficients admitting q-th roots one can clear the denominators
using only the finitely many monomials with exponents below q. -/
theorem root_bound_of_surjective_pow (h : IntermediateField.adjoin k (Set.range g) = ⊤)
    {q : ℕ} (hq : 0 < q) (hr : ∀ a : F, σ (a ^ q) = algebraMap F A a)
    (hk : Function.Surjective fun c : k ↦ c ^ q) :
    ∃ (C : ℕ) (d : F), d ≠ 0 ∧ ∀ (n : ℕ) (x : F), x ∈ box k g n →
      ∀ i, d * b.coord i (σ x) ∈ box k g (n / q + C) := by
  let r (f : ι → Fin q) := ∏ i, g i ^ (f i : ℕ)
  obtain ⟨C, d, hd, -, hd'⟩ := denominators h
    (finite_coordinates b σ (Set.finite_range r))
  refine ⟨C, d, hd, fun n x hx i ↦ ?_⟩
  suffices ∀ c : k, d * b.coord i (σ (c • x)) ∈ box k g (n / q + C) by
    simpa only [one_smul] using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨a, ha, f, he'⟩ := split_monomial (k := k) hq e he g
    intro c
    obtain ⟨u, rfl⟩ := hk c
    have hc := hd' _ ⟨r f, Set.mem_range_self f, i, rfl⟩
    have hu : algebraMap k F u * a ∈ box k g (n / q) :=
      (Algebra.smul_def u a) ▸ Submodule.smul_mem _ u ha
    rw [he', Algebra.smul_def, map_pow, ← mul_assoc, ← mul_pow, map_mul, hr,
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem hu hc
  | zero =>
    intro c
    rw [smul_zero, map_zero, map_zero, mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ h₁ h₂ =>
    intro c
    rw [smul_add, map_add, map_add, mul_add]
    exact Submodule.add_mem _ (h₁ c) (h₂ c)
  | smul a x _ ih =>
    intro c
    rw [smul_smul]
    exact ih _

/-- One common denominator suffices for all root coordinates. Apart from
a fixed additive constant, taking the root divides the size bound by `q`.
No separating transcendence basis is needed. -/
theorem root_bound [Finite k] (h : IntermediateField.adjoin k (Set.range g) = ⊤)
    {q : ℕ} (hq : 0 < q) (hr : ∀ a : F, σ (a ^ q) = algebraMap F A a) :
    ∃ (C : ℕ) (d : F), d ≠ 0 ∧ ∀ (n : ℕ) (x : F), x ∈ box k g n →
      ∀ i, d * b.coord i (σ x) ∈ box k g (n / q + C) := by
  apply root_bound_of_surjective_pow b σ h hq hr
  apply Finite.surjective_of_injective
  intro x y hxy
  apply (algebraMap k F).injective
  apply (algebraMap F A).injective
  rw [← hr, ← hr, ← map_pow, ← map_pow, show x ^ q = y ^ q from hxy]

end Fermat

end Nyll.NeukirchUchida.Positive
