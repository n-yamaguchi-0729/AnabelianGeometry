/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTensorCharacters

/-! # Diagonals and finite sets in a family of affine characters -/

public section

namespace AlgebraicCurve.Constructible.Family

open Algebra.TensorProduct
open scoped TensorProduct

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
  {x : I → A →ₐ[K] K} {y : J → A →ₐ[K] K}

theorem branch {p q r s : I → Prop} (hp : Family x p) (hq : Family x q)
    (hr : Family x r) (h₁ : ∀ i, p i → (s i ↔ q i))
    (h₂ : ∀ i, ¬p i → (s i ↔ r i)) :
    Family x s := by
  refine ((hp.inter hq).union (hp.compl.inter hr)).congr ?_
  intro i
  constructor
  · rintro (⟨hi, hq'⟩ | ⟨hi, hr'⟩)
    · exact (h₁ i hi).mpr hq'
    · exact (h₂ i hi).mpr hr'
  · intro hi
    by_cases him : p i
    · exact Or.inl ⟨him, (h₁ i him).mp hi⟩
    · exact Or.inr ⟨him, (h₂ i him).mp hi⟩

variable [Algebra.FiniteType K A]

theorem equal_characters (x : I → A →ₐ[K] K) (y : J → A →ₐ[K] K) :
    Family (box x y) (fun ij => x ij.1 = y ij.2) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  have h (a : A) : Family (box x y) (fun ij => x ij.1 a = y ij.2 a) := by
    refine (Family.zero ((a ⊗ₜ[K] (1 : A)) - (1 : A) ⊗ₜ[K] a)).congr ?_
    intro ij
    rw [map_sub, sub_eq_zero]
    change x ij.1 a * y ij.2 1 = x ij.1 1 * y ij.2 a ↔ _
    rw [map_one, map_one, mul_one, one_mul]
  refine (all_finset S (fun a _ => h a)).congr ?_
  intro ij
  exact ⟨fun he => AlgHom.ext_of_adjoin_eq_top hS (fun _ ha => he _ ha),
    fun he a _ => DFunLike.congr_fun he a⟩

theorem character_fiber (x : I → A →ₐ[K] K) (z : A →ₐ[K] K) :
    Family x (fun i => x i = z) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  have h (a : A) : Family x (fun i => x i a = z a) := by
    refine (Family.zero (a - algebraMap K A (z a))).congr ?_
    intro i
    rw [map_sub, (x i).commutes, Algebra.algebraMap_self_apply, sub_eq_zero]
  refine (all_finset S (fun a _ => h a)).congr ?_
  intro i
  exact ⟨fun he => AlgHom.ext_of_adjoin_eq_top hS (fun _ ha => he _ ha),
    fun he a _ => DFunLike.congr_fun he a⟩

theorem diagonal (hx : Function.Injective x) :
    Family (box x x) (fun ij => ij.1 = ij.2) :=
  (equal_characters x x).congr fun _ => hx.eq_iff

theorem point (hx : Function.Injective x) (j : I) : Family x (fun i => i = j) :=
  (character_fiber x (x j)).congr fun _ => hx.eq_iff

theorem finite (hx : Function.Injective x) {s : Set I} (hs : s.Finite) :
    Family x (fun i => i ∈ s) := by
  classical
  refine (some_finset hs.toFinset (fun j _ => point hx j)).congr ?_
  intro i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hs.mem_toFinset.mp hj
  · exact fun h => ⟨i, hs.mem_toFinset.mpr h, rfl⟩

end AlgebraicCurve.Constructible.Family
