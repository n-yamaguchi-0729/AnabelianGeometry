/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectionGalois
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Lifting the Frobenius of the finite constant field -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

variable {k R S : Type*} [Field k] [Finite k] [Field R] [Field S]
    [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S] [IsAlgClosure R S]

/-- A constant automorphism extends over the base if it fixes the constants
lying in the relative perfection of that base. -/
theorem extend_constants (e : Gal(algebraicClosure k S/k))
    (he : ∀ x : algebraicClosure k S, (x : S) ∈ perfectClosure R S → e x = x) :
    ∃ g : Gal(S/R), ∀ x : algebraicClosure k S, g x = (e x : S) := by
  have : IsAlgClosed S := IsAlgClosure.isAlgClosed R
  have := closure_perfection R S
  have : CompactSpace Gal(S/R) := (perfectionGalois R S).toHomeomorph.compactSpace
  let C := algebraicClosure k S
  have : IsAlgClosure k C := algebraicClosure.isAlgClosure k S
  have : T2Space Gal(C/k) := krullTopology_t2
  let f : Gal(S/R) →* Gal(C/k) :=
    (AlgEquiv.restrictNormalHom C).comp (AlgEquiv.restrictScalarsHom k)
  have hf (g : Gal(S/R)) (x : C) : (f g x : S) = g x :=
    (g.restrictScalars k).restrictNormal_commutes C x
  have hc : Continuous f := (InfiniteGalois.restrictNormalHom_continuous C).comp
    (InfiniteGalois.restrictScalarsHom_continuous k R S)
  have hh : (fixedField f.range).fixingSubgroup = f.range :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, (isCompact_range hc).isClosed⟩
  have hm : e ∈ f.range := by
    rw [← hh, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply he x
    rw [mem_perfection_iff_fixed]
    intro g
    rw [← hf, (mem_fixedField_iff _ _).mp hx (f g) ⟨g, rfl⟩]
  obtain ⟨g, hg⟩ := hm
  exact ⟨g, fun x ↦ by rw [← hg, hf]⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p] [Finite (algebraicClosure k R)]

omit [Finite k] [IsAlgClosure R S] in
include p in
/-- A constant in the relative perfection is fixed by the arithmetic
Frobenius for the full field of constants downstairs. -/
theorem constant_fixed {x : S} (hx : IsAlgebraic k x) (h : x ∈ perfectClosure R S) :
    x ^ Nat.card (algebraicClosure k R) = x := by
  have : CharP R p := charP_of_injective_ringHom (algebraMap k R).injective p
  have : CharP S p := charP_of_injective_ringHom (algebraMap k S).injective p
  obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).mp h
  have hya : IsAlgebraic k y := (isAlgebraic_algebraMap_iff (A := S)
    (algebraMap R S).injective).mp (hy.symm ▸ hx.pow (p ^ n))
  let C := algebraicClosure k R
  let a : C := ⟨y, mem_algebraicClosure_iff.mpr hya⟩
  let := Fintype.ofFinite C
  have he : y ^ Nat.card C = y := by
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (FiniteField.pow_card a)
  apply iterateFrobenius_inj S p n
  rw [iterateFrobenius_def, iterateFrobenius_def, pow_right_comm, ← hy, ← map_pow, he]

include p in
/-- When the constants are finite, the same element acts by the
arithmetic Frobenius on every algebraic constant in the closure. -/
theorem lift_finite_frobenius :
    ∃ g : Gal(S/R), ∀ x : S, IsAlgebraic k x → g x = x ^ Nat.card (algebraicClosure k R) := by
  have : IsAlgClosed S := IsAlgClosure.isAlgClosed R
  let C := algebraicClosure k S
  let D := algebraicClosure k R
  let := Fintype.ofFinite D
  have : CharP D p := charP_of_injective_ringHom (algebraMap k D).injective p
  have : CharP C p := charP_of_injective_ringHom (algebraMap k C).injective p
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  obtain ⟨n, -, hn⟩ := FiniteField.card D p
  have hf (x : C) : iterateFrobeniusEquiv C p n x = x ^ Nat.card D := by
    rw [iterateFrobeniusEquiv_def, Nat.card_eq_fintype_card, hn]
  have he (x : k) :
      iterateFrobeniusEquiv C p n (algebraMap k C x) = algebraMap k C x := by
    have h : x ^ Nat.card D = x := by
      rw [Nat.card_eq_fintype_card]
      apply (algebraMap k D).injective
      rw [map_pow, FiniteField.pow_card]
    rw [hf, ← map_pow, h]
  let e : Gal(C/k) := AlgEquiv.ofCommutes (iterateFrobeniusEquiv C p n) he
  have h (x : C) (hx : (x : S) ∈ perfectClosure R S) : e x = x := by
    apply Subtype.ext
    change ((iterateFrobeniusEquiv C p n x : C) : S) = x
    rw [hf]
    exact constant_fixed (p := p) (mem_algebraicClosure_iff.mp x.property) hx
  obtain ⟨g, hg⟩ := extend_constants e h
  refine ⟨g, fun x hx ↦ ?_⟩
  let a : C := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  exact (hg a).trans (congrArg Subtype.val (hf a))

include k in
/-- Raising a lift by a positive exponent permits normalization modulo ℓ²
while retaining a nontrivial action on the ℓ-primary tower. -/
theorem normalized_frobenius {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hne : ℓ ≠ p) :
    ∃ (g : Gal(S/R)) (q : ℕ), 1 < q ∧ q ≡ 1 [MOD ℓ ^ 2] ∧
      ∀ (n : ℕ) (z : S), z ^ ℓ ^ n = 1 → g z = z ^ q := by
  let D := algebraicClosure k R
  let q := Nat.card D
  let := Fintype.ofFinite D
  have : CharP D p := charP_of_injective_ringHom (algebraMap k D).injective p
  have hq : 1 < q := by
    rw [show q = Fintype.card D from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hc : q.Coprime (ℓ ^ 2) := by
    obtain ⟨n, hp, he⟩ := FiniteField.card D p
    rw [show q = Fintype.card D from Nat.card_eq_fintype_card, he]
    exact (((Nat.coprime_primes hp hℓ.out).mpr hne.symm).pow_left n).pow_right 2
  let m := (ℓ ^ 2).totient
  have hm : 0 < m := Nat.totient_pos.mpr (pow_pos hℓ.out.pos _)
  obtain ⟨g, hg⟩ := lift_finite_frobenius (p := p) (k := k) (R := R) (S := S)
  have hpow (z : S) (hz : IsAlgebraic k z) (a : ℕ) : (g ^ a) z = z ^ q ^ a := by
    induction a with
    | zero => simp only [pow_zero, pow_one, AlgEquiv.one_apply]
    | succ a ih =>
      rw [pow_succ' g, AlgEquiv.mul_apply, ih, map_pow, hg z hz, pow_succ' q, pow_mul]
  refine ⟨g ^ m, q ^ m, one_lt_pow₀ hq hm.ne', Nat.ModEq.pow_totient hc, fun n z hz ↦ ?_⟩
  exact hpow z (IsAlgebraic.of_pow (pow_pos hℓ.out.pos n)
    (by rw [hz]; exact isAlgebraic_one)) m

end Nyll.NeukirchUchida.Positive
