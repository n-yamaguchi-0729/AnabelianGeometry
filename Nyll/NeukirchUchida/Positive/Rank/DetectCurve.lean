/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.MatchedRoots
public import Nyll.NeukirchUchida.Positive.Rank.RankObstruction
public import Nyll.NeukirchUchida.Positive.Rank.DetectInfinite
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve

/-! # Detection of global function fields in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

universe u

variable {K L B : Type*} {A : Type u} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra (RatFunc l) L] [IsScalarTower l (RatFunc l) L]
    [FunctionField l L] (φ : Gal(A/K) ≃ₜ* Gal(B/L))

omit [Finite k] [Algebra.EssFiniteType k K] in
private theorem same_trdeg {D : Type*} [Field D] [Algebra K D] [Algebra k D]
    [IsScalarTower k K D] [FiniteDimensional K D] {n : ℕ} (hn : Algebra.trdeg k K = n) :
    Algebra.trdeg k D = n := by
  have h := lift_trdeg_add_eq k K D
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, hn, Cardinal.lift_natCast] at h
  exact Cardinal.lift_inj.mp (h.symm.trans (Cardinal.lift_natCast n).symm)

include φ l in
private theorem exclude_level {p ℓ : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    [Fact ℓ.Prime] (ho : Odd ℓ) (hne : ℓ ≠ p) {d : ℕ}
    (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ)) {D : Type u} {C : Type*}
    [Field D] [Field C] [Algebra K D] [Algebra L C] [FiniteDimensional K D]
    [FiniteDimensional L C] (i : D →+* A) (j : C →+* B)
    (hi : ∀ x, algebraMap K A x = i (algebraMap K D x))
    (hj : ∀ x, algebraMap L B x = j (algebraMap L C x))
    (h : ∀ g : Gal(A/K), (∀ x, g (i x) = i x) ↔ ∀ y, φ g (j y) = j y)
    {ζ : D} {ξ : C} (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ) : False := by
  let _ : Algebra D A := i.toAlgebra
  let _ : Algebra C B := j.toAlgebra
  have : IsScalarTower K D A := IsScalarTower.of_algebraMap_eq hi
  have : IsScalarTower L C B := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure D A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) D⟩
  have : IsAlgClosure C B :=
    ⟨IsAlgClosure.isAlgClosed L, Algebra.IsAlgebraic.tower_top (K := L) C⟩
  obtain ⟨ψ, _⟩ := restrict_absolute (D := D) (C := C) φ h
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  let _ : Algebra l C := ((algebraMap L C).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower l L C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : CharP D p := charP_of_injective_ringHom (algebraMap K D).injective p
  have : CharP C p := charP_of_injective_ringHom (algebraMap L C).injective p
  let q := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra l L C
  let _ : Algebra (RatFunc l) C := q.val
  have : IsScalarTower l (RatFunc l) C := q.property.1
  have : FunctionField l C := q.property.2
  exact rank_obstruction (K := D) (L := C) (A := A) (B := B) (k := k) ψ l ho hne hζ hξ
    (same_trdeg k hd)

include φ l in
private theorem exclude_higher_rank {p ℓ : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    [Fact ℓ.Prime] (ho : Odd ℓ) (hne : ℓ ≠ p) {d : ℕ}
    (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ)) : False := by
  obtain ⟨D, C, m, ⟨ζ, hζ⟩, ξ, hξ⟩ := matched_roots φ hne hne
  exact exclude_level k l φ ho hne hd (sepLevelMap D) (sepLevelMap C)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fixes_level m) hζ hξ

include l φ in
/-- An isomorphism with the absolute group of a global function field
forces transcendence degree one on every finitely generated source over
a finite field. Neither equal characteristic nor an isomorphism of
constants is required as input. -/
theorem trdeg_eq_one_of_curve_iso : Algebra.trdeg k K = 1 := by
  have : Infinite K := infinite_of_curve_iso l φ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  match d with
  | 0 =>
    have : Algebra.IsAlgebraic k K := trdeg_eq_zero_iff.mp (hd.trans Nat.cast_zero)
    have : Module.Finite k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Finite K := Module.finite_of_finite k
    exact False.elim (not_finite K)
  | 1 => exact hd.trans Nat.cast_one
  | d + 2 =>
    have : Infinite (RatFunc l) := Infinite.of_injective _ (RatFunc.algebraMap_injective l)
    have : Infinite L := Infinite.of_injective _ (algebraMap (RatFunc l) L).injective
    have := FunctionField.essFiniteType l L
    obtain h | ⟨p, hp, hc⟩ := CharP.exists' k
    · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
      exact False.elim (not_finite k)
    have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
    have he := ringChar_eq_of_iso (k := k) (l := l) φ
    have : CharP L p := (ringChar.eq_iff (R := L)).mp (he.symm.trans (ringChar.eq K p))
    obtain ⟨ℓ, hl, hℓ⟩ := Nat.exists_infinite_primes (p + 3)
    have : Fact ℓ.Prime := ⟨hℓ⟩
    exact False.elim (exclude_higher_rank k l φ (hℓ.odd_of_ne_two (by omega))
      (show ℓ ≠ p by omega) hd)

end Nyll.NeukirchUchida.Positive
