/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom

/-! # Euler characteristic of an ordered cover -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- Truncate an alternating sum of natural ranks at the given length. -/
def alternatingRankSum (r : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (r i : ℤ)

theorem alternatingRankSum_stable {r : ℕ → ℕ} {a b : ℕ}
    (zero : ∀ i, a ≤ i → r i = 0) (h : a ≤ b) :
    alternatingRankSum r a = alternatingRankSum r b := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    rw [ih]
    simp only [alternatingRankSum, Finset.sum_range_succ, zero n hn, Nat.cast_zero, mul_zero,
      add_zero]

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

/-- The bundled modules permit uniform statements about all degrees, including degree zero. -/
def cohomologyTerm : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R (F.H0 K)
  | n + 1 => ModuleCat.of R (F.HSucc K n)

/-- Rank of the indicated Čech cohomology term. -/
def cechFinrank (i : ℕ) : ℕ := Module.finrank R (F.cohomologyTerm K i)

/-- Alternating sum of Čech cohomology ranks. -/
def eulerChar : ℤ := alternatingRankSum (F.cechFinrank K) (Fintype.card K.ι)

theorem cechFinrank_zero : F.cechFinrank K 0 = Module.finrank R (F.H0 K) := rfl

theorem cechFinrank_succ (i : ℕ) : F.cechFinrank K (i + 1) = Module.finrank R (F.HSucc K i) := rfl

theorem eulerChar_def :
    F.eulerChar K = ∑ i ∈ Finset.range (Fintype.card K.ι), (-1 : ℤ) ^ i * (F.cechFinrank K i : ℤ)
      := rfl

theorem cechFinrank_eq_of_cech_equiv {W : Scheme.{u}} {ρ : W ⟶ Spec (.of R)}
    (G : OModulePresheaf ρ) (L : W.OrderedAffineCover)
    (h₀ : Nonempty (F.H0 K ≃ₗ[R] G.H0 L))
    (hs : ∀ i, Nonempty (F.HSucc K i ≃ₗ[R] G.HSucc L i)) :
    F.cechFinrank K = G.cechFinrank L := by
  funext i
  exact Nat.casesOn (motive := fun j => F.cechFinrank K j = G.cechFinrank L j) i
    (Classical.choice h₀).finrank_eq fun j => (Classical.choice (hs j)).finrank_eq

theorem eulerChar_eq_of_cech_equiv {G : OModulePresheaf π}
    (h₀ : Nonempty (F.H0 K ≃ₗ[R] G.H0 K))
    (hs : ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] G.HSucc K i)) :
    F.eulerChar K = G.eulerChar K :=
  congrArg (fun r => alternatingRankSum r (Fintype.card K.ι))
    (F.cechFinrank_eq_of_cech_equiv K G K h₀ hs)

theorem cechFinrank_eq_zero_of_subsingleton_cochain [Nontrivial R] {i : ℕ}
    (h : Subsingleton (F.cochain K i)) : F.cechFinrank K i = 0 := by
  have : Subsingleton (F.cohomologyTerm K i) := by
    cases i with
    | zero => exact inferInstanceAs (Subsingleton (F.H0 K))
    | succ n => exact inferInstanceAs (Subsingleton (F.HSucc K n))
  exact Module.finrank_zero_of_subsingleton

theorem cechFinrank_eq_zero_of_card_le [Nontrivial R] {i : ℕ} (h : Fintype.card K.ι ≤ i) :
    F.cechFinrank K i = 0 :=
  F.cechFinrank_eq_zero_of_subsingleton_cochain K (F.subsingleton_cochain_of_card_le K h)

theorem eulerChar_eq_sum_range_of_card_le [Nontrivial R] {N : ℕ} (h : Fintype.card K.ι ≤ N) :
    F.eulerChar K = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (F.cechFinrank K i : ℤ) :=
  alternatingRankSum_stable (r := F.cechFinrank K)
    (fun _ h => F.cechFinrank_eq_zero_of_card_le K h) h

theorem subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le :
    (∀ i : ℕ, Fintype.card K.ι ≤ i → IsEmpty (K.Idx i)) ∧
    (∀ i : ℕ, Fintype.card K.ι ≤ i → Subsingleton (F.cochain K i)) ∧
    (∀ i : ℕ, Fintype.card K.ι ≤ i + 1 → Subsingleton (F.HSucc K i)) ∧
    (Nontrivial R →
      (∀ i : ℕ, Fintype.card K.ι ≤ i → F.cechFinrank K i = 0) ∧
      (∀ N : ℕ, Fintype.card K.ι ≤ N →
        F.eulerChar K = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (F.cechFinrank K i : ℤ))) := by
  exact ⟨fun _ h => K.isEmpty_idx_of_card_le h, fun _ h => F.subsingleton_cochain_of_card_le K h,
    fun _ h => F.subsingleton_HSucc_of_card_le K h, fun _ =>
      ⟨fun _ h => F.cechFinrank_eq_zero_of_card_le K h,
        fun _ h => F.eulerChar_eq_sum_range_of_card_le K h⟩⟩

theorem eulerChar_eq_zero_of_subsingleton [Nontrivial R] [IsSeparated π]
    (hF : ∀ U : V.affineOpens, Subsingleton (F.obj U.val)) : F.eulerChar K = 0 := by
  have vanish (n : ℕ) (_ : 0 ≤ n) : F.cechFinrank K n = 0 := by
    apply F.cechFinrank_eq_zero_of_subsingleton_cochain K
    exact ⟨fun x y => funext fun s =>
      @Subsingleton.elim _ (hF (K.affineInter π s)) (x s) (y s)⟩
  exact (alternatingRankSum_stable vanish (Nat.zero_le (Fintype.card K.ι))).symm.trans
    (Finset.sum_range_zero _)

end AlgebraicGeometry.OModulePresheaf
