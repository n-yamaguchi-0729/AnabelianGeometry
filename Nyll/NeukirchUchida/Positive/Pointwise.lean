/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Perfection
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Surjectivity of limits of isomorphisms of algebraic extensions -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IntermediateField

variable {ι K A B : Type*} [Field K] [Field A] [Field B]
    {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Algebra K A] [Algebra.IsAlgebraic K A]

include k K in
private theorem finite_test :
    ∃ s : Set A, s.Finite ∧ ∀ f : A →+* A, (∀ x ∈ s, f x = x) → Function.Surjective f := by
  obtain ⟨t, ht⟩ := fg_top k K
  let u := (t : Set K) ∪ Set.range (algebraMap k K)
  have hu : u.Finite := t.finite_toSet.union (Set.finite_range _)
  refine ⟨_, hu.image (algebraMap K A), fun f hf ↦ ?_⟩
  have hc (x : K) : f (algebraMap K A x) = algebraMap K A x := by
    have hx : x ∈ adjoin k (t : Set K) := ht.symm ▸ mem_top
    induction hx using adjoin_induction with
    | mem x hx => exact hf _ ⟨_, Or.inl hx, rfl⟩
    | algebraMap c => exact hf _ ⟨_, Or.inr ⟨c, rfl⟩, rfl⟩
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let g : A →ₐ[K] A := { __ := f, commutes' := hc }
  exact (Algebra.IsAlgebraic.algHom_bijective g).2

include k K in
private theorem surjective_limit {l : Filter ι} [l.NeBot] (f : ι → B ≃+* A)
    (e : B →+* A) (he : ∀ x : B, ∀ᶠ i in l, f i x = e x) : Function.Surjective e := by
  obtain ⟨s, hs, h⟩ := finite_test (A := A) (K := K) (k := k)
  obtain ⟨i₀, -⟩ := (he 0).exists
  let w := f i₀
  obtain ⟨i, hi⟩ := (hs.eventually_all.mpr (fun x _ ↦ he (w.symm x))).exists
  let u := (f i).symm.trans w
  let a := u.toRingHom.comp (e.comp w.symm.toRingHom)
  have ha : Function.Surjective a := h a (by
    intro x hx
    change w ((f i).symm (e (w.symm x))) = x
    rw [← hi x hx, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply])
  intro x
  obtain ⟨y, hy⟩ := ha (u x)
  exact ⟨w.symm y, u.injective hy⟩

include k K in
/-- A pointwise stabilizing family has a limiting isomorphism. Its inverse
need not be chosen simultaneously. Surjectivity follows by testing only
a finite generating set for a field over which the target is algebraic. -/
theorem exists_pointwise_limit {l : Filter ι} [l.NeBot] (f : ι → B ≃+* A)
    (h : ∀ x : B, ∃ y : A, ∀ᶠ i in l, f i x = y) :
    ∃ e : B ≃+* A, ∀ x : B, ∀ᶠ i in l, f i x = e x := by
  choose e he using h
  let t : B →+* A := {
    toFun := e
    map_one' := by obtain ⟨i, hi⟩ := (he 1).exists; rw [← hi, map_one]
    map_zero' := by obtain ⟨i, hi⟩ := (he 0).exists; rw [← hi, map_zero]
    map_add' := by
      intro x y
      obtain ⟨i, hxy, hx, hy⟩ := ((he (x + y)).and ((he x).and (he y))).exists
      rw [← hxy, ← hx, ← hy, map_add]
    map_mul' := by
      intro x y
      obtain ⟨i, hxy, hx, hy⟩ := ((he (x * y)).and ((he x).and (he y))).exists
      rw [← hxy, ← hx, ← hy, map_mul] }
  exact ⟨RingEquiv.ofBijective t
    ⟨t.injective, surjective_limit (k := k) (K := K) (l := l) f t he⟩, he⟩

end Nyll.NeukirchUchida.Positive
