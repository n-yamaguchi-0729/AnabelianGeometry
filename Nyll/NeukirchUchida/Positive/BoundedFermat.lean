/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Fermat

/-! # Bounded representatives for Frobenius orbits over perfect constants -/

public section

universe u

open Module

namespace Nyll.NeukirchUchida.Positive

namespace Fermat

variable {k : Type u} {F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
    {g : ι → F} {q : ℕ}

private theorem root_triple {A J : Type*} [Field A] [Algebra F A]
    (b : Basis J F A) (σ : F →+* A) (hr : ∀ a : F, σ (a ^ q) = algebraMap F A a)
    {C : ℕ} {d : F} (hd : d ≠ 0)
    (hc : ∀ n, ∀ x ∈ box k g n, ∀ i, d * b.coord i (σ x) ∈ box k g (n / q + C))
    {n : ℕ} {z x y : F} (hz : z ≠ 0) (hz' : z ∈ box k g n)
    (hx : z * x ^ q ∈ box k g n) (hy : z * y ^ q ∈ box k g n) :
    ∃ w ≠ (0 : F), w ∈ box k g (n / q + C) ∧
      w * x ∈ box k g (n / q + C) ∧ w * y ∈ box k g (n / q + C) := by
  obtain ⟨i, hi⟩ : ∃ i, b.coord i (σ z) ≠ 0 := by
    by_contra! h
    apply (map_ne_zero σ).mpr hz
    apply b.ext_elem
    intro i
    rw [← b.coord_apply, ← b.coord_apply, map_zero, h]
  have hm (a : F) (ha : z * a ^ q ∈ box k g n) :
      d * b.coord i (σ z) * a ∈ box k g (n / q + C) := by
    have he := hc _ _ ha i
    rwa [mul_comm z, map_mul, hr, ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_left_comm, mul_comm a] at he
  exact ⟨_, mul_ne_zero hd hi, hc _ _ hz' i, hm x hx, hm y hy⟩

/-- Over arbitrary perfect constants the first coordinates of Fermat
points have bounded representatives modulo Frobenius. Both the numerator
and the denominator lie in one fixed finite-dimensional space. -/
theorem bounded_orbits [PerfectField k] (hg : IntermediateField.adjoin k (Set.range g) = ⊤)
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
    ∃ M : ℕ, ∀ x y : F, x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) = 1 →
      ∃ a z : F, z ≠ 0 ∧ z ∈ box k g M ∧ z * a ∈ box k g M ∧ ∃ i : ℕ, a ^ p ^ i = x := by
  classical
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  let q := p ^ 2
  have hq : 4 ≤ q := Nat.pow_le_pow_left hp.out.two_le 2
  let e := iterateFrobeniusEquiv (AlgebraicClosure F) p 2
  let σ := e.symm.toRingHom.comp (algebraMap F _)
  have hr (a : F) : σ (a ^ q) = algebraMap F (AlgebraicClosure F) a := by
    apply e.symm_apply_eq.mpr
    rw [map_pow]
    rfl
  let b := Basis.ofVectorSpace F (AlgebraicClosure F)
  have hs : Function.Surjective fun c : k ↦ c ^ q :=
    (iterateFrobeniusEquiv k p 2).surjective
  obtain ⟨C, d, hd, hc⟩ := root_bound_of_surjective_pow b σ hg (by omega : 0 < q) hr hs
  refine ⟨4 * C, fun x y h ↦ ?_⟩
  let P (n : ℕ) := ∃ (a c z : F) (i : ℕ), z ≠ 0 ∧ z ∈ box k g n ∧
    z * a ∈ box k g n ∧ z * c ∈ box k g n ∧ a ^ (q + 1) + c ^ (q + 1) = 1 ∧ a ^ p ^ i = x
  have hex : ∃ n, P n := by
    obtain ⟨n, z, hz, hz', he⟩ := denominators hg (Set.toFinite ({x, y} : Set F))
    exact ⟨n, x, y, z, 0, hz, hz', he x (Or.inl rfl), he y (Or.inr rfl), h,
      by rw [pow_zero, pow_one]⟩
  obtain ⟨a, c, z, i, hz, hz', ha, he, hpt, hi⟩ := Nat.find_spec hex
  have hdv : Nat.find hex / q ≤ Nat.find hex / 4 := Nat.div_le_div_left hq (by decide)
  have hb : Nat.find hex ≤ 4 * C := by
    by_cases hprim : ∃ u v : F, u ^ q = a ∧ v ^ q = c
    · obtain ⟨u, v, rfl, rfl⟩ := hprim
      obtain ⟨w, hw, hw', hu, hv⟩ := root_triple b σ hr hd hc hz hz' ha he
      have hf : u ^ (q + 1) + v ^ (q + 1) = 1 := by
        apply iterateFrobenius_inj F p 2
        rw [map_one, map_add, map_pow, map_pow, iterateFrobenius_def, iterateFrobenius_def]
        exact hpt
      have hle := Nat.find_min' hex (show P (Nat.find hex / q + C) from
        ⟨u, v, w, 2 + i, hw, hw', hu, hv, hf, by rw [pow_add, pow_mul]; exact hi⟩)
      omega
    obtain ⟨w, hw, hw', hu, hv⟩ := contraction b σ hr hd hc hpt hprim hz hz' ha he
    have hle := Nat.find_min' hex (show P (2 * (Nat.find hex / q + C)) from
      ⟨a, c, w, i, hw, hw', hu, hv, hpt, hi⟩)
    omega
  exact ⟨a, z, hz, box_mono k g hb hz', box_mono k g hb ha, i, hi⟩

end Fermat

end Nyll.NeukirchUchida.Positive
