/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RankTransport
public import Nyll.NeukirchUchida.Positive.Rank.RankBound
public import Nyll.NeukirchUchida.Positive.Rank.FiniteFlags
public import Nyll.NeukirchUchida.Positive.Rank.MatchedRoots

/-! # Absolute Galois groups determine transcendence degree in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

universe u v

variable {K : Type u} {L : Type v} {A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

omit [Finite k] [Algebra.EssFiniteType k K] in
/-- A finite extension preserves the finite transcendence degree. -/
theorem trdeg_finite_level {D : Type*} [Field D] [Algebra K D] [Algebra k D]
    [IsScalarTower k K D] [FiniteDimensional K D] {n : ℕ} (hn : Algebra.trdeg k K = n) :
    Algebra.trdeg k D = n := by
  have h := lift_trdeg_add_eq k K D
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, hn, Cardinal.lift_natCast] at h
  exact Cardinal.lift_inj.mp (h.symm.trans (Cardinal.lift_natCast n).symm)

section Level

universe w

variable {S : Type w} [Field S] [Algebra K S] [IsAlgClosure K S]

omit [Algebra.EssFiniteType l L] in
private theorem rank_level {p q ℓ : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact ℓ.Prime]
    [CharP K p] [CharP L q] (ψ : Gal(S/K) ≃ₜ* Gal(B/L))
    (ho : Odd ℓ) (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q)
    {d e : ℕ} (hd : Algebra.trdeg k K = d) (he : Algebra.trdeg l L = e)
    {D : Type w} {C : Type*} [Field D] [Field C] [Algebra K D] [Algebra L C]
    [FiniteDimensional K D] [FiniteDimensional L C] (i : D →+* S) (j : C →+* B)
    (hi : ∀ x, algebraMap K S x = i (algebraMap K D x))
    (hj : ∀ x, algebraMap L B x = j (algebraMap L C x))
    (h : ∀ g : Gal(S/K), (∀ x, g (i x) = i x) ↔ ∀ y, ψ g (j y) = j y)
    {ζ : D} {ξ : C} (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ) : d ≤ e := by
  let _ : Algebra D S := i.toAlgebra
  let _ : Algebra C B := j.toAlgebra
  have : IsScalarTower K D S := IsScalarTower.of_algebraMap_eq hi
  have : IsScalarTower L C B := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure D S :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) D⟩
  have : IsAlgClosure C B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) C⟩
  obtain ⟨η, _⟩ := restrict_absolute (D := D) (C := C) ψ h
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  let _ : Algebra l C := ((algebraMap L C).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower l L C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : CharP D p := charP_of_injective_ringHom (algebraMap K D).injective p
  have : CharP C q := charP_of_injective_ringHom (algebraMap L C).injective q
  have hℓ := (Fact.out : ℓ.Prime)
  obtain ⟨V, hv, a, ha⟩ := exists_finite_flag hℓ.ne_zero (trdeg_finite_level k (D := D) hd)
  obtain ⟨U, rfl⟩ := Horizontal.prolong (A := S) V
  obtain ⟨W, b, hb⟩ := independent_values_transport (U := U) η ho h₁ h₂ hζ hξ ha
  have hle := hb.le_trdeg l hℓ.one_lt
  rw [trdeg_finite_level l (D := C) he] at hle
  exact_mod_cast hle

end Level

private theorem finite_prime (F : Type*) [Field F] [Finite F] :
    ∃ p : ℕ, Fact p.Prime ∧ CharP F p := by
  obtain h | ⟨p, hp, hc⟩ := CharP.exists' F
  · have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact False.elim (not_finite F)
  exact ⟨p, hp, hc⟩

include φ in
omit [Algebra.EssFiniteType l L] in
private theorem compare_ranks {d e : ℕ} (hd : Algebra.trdeg k K = d)
    (he : Algebra.trdeg l L = e) : d ≤ e := by
  obtain ⟨p, hp, hc⟩ := finite_prime k
  obtain ⟨q, hq, hq'⟩ := finite_prime l
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP L q := charP_of_injective_ringHom (algebraMap l L).injective q
  obtain ⟨ℓ, hl, hℓ⟩ := Nat.exists_infinite_primes (p + q + 3)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h₁ : ℓ ≠ p := by omega
  have h₂ : ℓ ≠ q := by omega
  obtain ⟨D, C, m, ⟨ζ, hζ⟩, ξ, hξ⟩ := matched_roots φ h₁ h₂
  exact rank_level k l φ (hℓ.odd_of_ne_two (by omega)) h₁ h₂ hd he (sepLevelMap D)
    (sepLevelMap C) (fun _ ↦ rfl) (fun _ ↦ rfl) (fixes_level m) hζ hξ

include φ in
/-- Over finite fields, the absolute Galois group determines the full
transcendence degree, including degree zero. Neither the characteristic
nor the coefficient fields need to be identified in advance. -/
theorem trdeg_eq_of_iso :
    Cardinal.lift.{v} (Algebra.trdeg k K) = Cardinal.lift.{u} (Algebra.trdeg l L) := by
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 l L)
  have heq := le_antisymm (compare_ranks k l φ hd he) (compare_ranks l k φ.symm he hd)
  rw [hd, he, Cardinal.lift_natCast, Cardinal.lift_natCast, heq]

end Nyll.NeukirchUchida.Positive
