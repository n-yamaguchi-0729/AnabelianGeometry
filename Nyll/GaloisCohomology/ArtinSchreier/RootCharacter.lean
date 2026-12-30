/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Nyll.GaloisCohomology.Topology.AlgebraicGaloisOrbits
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Tactic.LinearCombination
import StacksCore.FieldTheory.ArtinSchreier

/-!
# Continuous Artin–Schreier characters from roots

The Frobenius-fixed elements are exactly the prime field. Thus the difference
between a root and its Galois translate gives a continuous cyclic character.
-/

@[expose] public section

namespace ArtinSchreierTheory
variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [CharP Ω p]

/-- The fixed elements of the prime Frobenius come from the prime field. -/
theorem exists_zmod_of_pow_eq {x : Ω} (hx : x ^ p = x) :
    ∃ z : ZMod p, (ZMod.castHom (dvd_refl p) Ω) z = x := by
  have hx0 : x ^ p - x = (0 : Ω) ^ p - 0 := by
    rw [hx, sub_self, sub_zero, zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨i, -, hi⟩ := _root_.exists_eq_add_of_pow_sub_eq_pow_sub hx0
  refine ⟨(i : ZMod p), ?_⟩
  simpa only [map_natCast, zero_add] using hi.symm

variable {K : Type*} [Field K] [Algebra K Ω]

/-- The difference of an Artin–Schreier root and its Galois translate is Frobenius fixed. -/
theorem rootDifference_pow_eq (a : K) (β : Ω)
    (hβ : β ^ p - β = algebraMap K Ω a) (σ : Gal(Ω/K)) :
    (σ β - β) ^ p = σ β - β := by
  rw [sub_pow_char]
  have hσ := congrArg σ hβ
  rw [map_sub, map_pow, σ.commutes] at hσ
  linear_combination hσ - hβ

/-- The prime-field coordinate of the difference between a root and its Galois translate. -/
noncomputable def rootCharacterValue (a : K) (β : Ω)
    (hβ : β ^ p - β = algebraMap K Ω a) (σ : Gal(Ω/K)) : ZMod p :=
  (exists_zmod_of_pow_eq p Ω (rootDifference_pow_eq p Ω a β hβ σ)).choose

theorem rootCharacterValue_cast (a : K) (β : Ω)
    (hβ : β ^ p - β = algebraMap K Ω a) (σ : Gal(Ω/K)) :
    (ZMod.castHom (dvd_refl p) Ω) (rootCharacterValue p Ω a β hβ σ) = σ β - β :=
  (exists_zmod_of_pow_eq p Ω (rootDifference_pow_eq p Ω a β hβ σ)).choose_spec

variable [Algebra.IsIntegral K Ω]

/-- The continuous cyclic character defined by a root of an Artin–Schreier equation. -/
noncomputable def rootCharacter (a : K) (β : Ω)
    (hβ : β ^ p - β = algebraMap K Ω a) :
    Gal(Ω/K) →ₜ* Multiplicative (ZMod p) where
  toFun σ := Multiplicative.ofAdd (rootCharacterValue p Ω a β hβ σ)
  map_one' := by
    change rootCharacterValue p Ω a β hβ 1 = 0
    apply (ZMod.castHom (dvd_refl p) Ω).injective
    rw [rootCharacterValue_cast, map_zero]
    exact sub_self β
  map_mul' σ τ := by
    change rootCharacterValue p Ω a β hβ (σ * τ) =
      rootCharacterValue p Ω a β hβ σ + rootCharacterValue p Ω a β hβ τ
    apply (ZMod.castHom (dvd_refl p) Ω).injective
    rw [map_add, rootCharacterValue_cast, rootCharacterValue_cast, rootCharacterValue_cast]
    have hfix : σ (τ β - β) = τ β - β := by
      rw [← rootCharacterValue_cast p Ω a β hβ τ]
      simp only [ZMod.castHom_apply, ZMod.cast_eq_val, map_natCast]
    change σ (τ β) - β = (σ β - β) + (τ β - β)
    rw [map_sub] at hfix
    linear_combination hfix
  continuous_toFun := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    obtain ⟨U, hU, hσ, hconst⟩ :=
      (GaloisCohomology.isLocallyConstant_galois_apply (K := K) β).exists_open σ
    refine ⟨U, hU, hσ, ?_⟩
    intro τ hτ
    apply congrArg Multiplicative.ofAdd
    apply (ZMod.castHom (dvd_refl p) Ω).injective
    rw [rootCharacterValue_cast, rootCharacterValue_cast, hconst τ hτ]

theorem rootCharacter_cast (a : K) (β : Ω)
    (hβ : β ^ p - β = algebraMap K Ω a) (σ : Gal(Ω/K)) :
    (ZMod.castHom (dvd_refl p) Ω) ((rootCharacter p Ω a β hβ σ).toAdd) = σ β - β :=
  rootCharacterValue_cast p Ω a β hβ σ

/-- The Artin–Schreier character is independent of the chosen root. -/
theorem rootCharacter_eq (a : K) (β γ : Ω)
    (hβ : β ^ p - β = algebraMap K Ω a)
    (hγ : γ ^ p - γ = algebraMap K Ω a) :
    rootCharacter p Ω a β hβ = rootCharacter p Ω a γ hγ := by
  obtain ⟨i, -, hi⟩ := _root_.exists_eq_add_of_pow_sub_eq_pow_sub (hβ.trans hγ.symm)
  apply ContinuousMonoidHom.ext
  intro σ
  change (rootCharacter p Ω a β hβ σ).toAdd = (rootCharacter p Ω a γ hγ σ).toAdd
  apply (ZMod.castHom (dvd_refl p) Ω).injective
  rw [rootCharacter_cast, rootCharacter_cast]
  have hfix : σ (β - γ) = β - γ := by
    rw [hi, add_sub_cancel_left, map_natCast]
  rw [map_sub] at hfix
  linear_combination hfix

end ArtinSchreierTheory
