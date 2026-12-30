/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGlobalSign
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPicardExtension

/-! # Global agreement with one of the two maps over a double cover -/

public section

universe u

namespace AlgebraicCurve.Pic0

variable {K F L : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (p : Place K F) (q : Place K L)

local notation "d₁" => IsCurveOver.deg_eq_one_of_isAlgClosed p
local notation "d₂" => IsCurveOver.deg_eq_one_of_isAlgClosed q
local notation "a₁" => placeDifference p d₁
local notation "a₂" => placeDifference q d₂

/-- In positive genus the ordinary class of a pointed difference
determines its endpoint. -/
theorem placeDifference_injective_of_genus_pos (hg : 0 < genusFF K L) :
    Function.Injective a₂ := by
  let E := Modulus.zeroEquivPic0 (K := K) (F := L)
  have he (v : Place K L) : E ((0 : Modulus K L).classAbel q rfl d₂ v) = a₂ v :=
    Modulus.toPic0_classAbel_of_away 0 q rfl d₂ v rfl
  intro v w hv
  apply Modulus.classAbel_injective_of_genus_pos (0 : Modulus K L) q rfl rfl hg
  exact E.injective ((he v).trans (hv.trans (he w).symm))

/-- Let an Abel correspondence agree cofinitely with the unordered pair
of candidates over a double cover. The candidate maps have constant
sum of their Abel classes, and the first acts injectively on the
Jacobian. One candidate must work at every point. -/
theorem eq_or_eq_of_cofinite_abel_pair
    (hg : 0 < genusFF K L) (e f g : Place K F → Place K L)
    (φ ψ : Pic0 K F →+ Pic0 K L) (hi : Function.Injective ψ)
    (he : ∀ v, φ (a₁ v) = a₂ (e v))
    (hf : ∀ v, ψ (a₁ v) = a₂ (f v) - a₂ (f p))
    (hsum : ∀ v, a₂ (f v) + a₂ (g v) = a₂ (f p) + a₂ (g p))
    (S : Set (Place K F)) (hs : S.Finite) (h : ∀ v ∉ S, e v = f v ∨ e v = g v) :
    e = f ∨ e = g := by
  have hp (v : Place K F) : a₂ (f v) = a₂ (f p) + ψ (a₁ v) := by
    rw [hf, add_sub_cancel]
  have hq (v : Place K F) : a₂ (g v) = a₂ (g p) - ψ (a₁ v) := by
    have t := hsum v
    rw [hp] at t
    apply eq_sub_iff_add_eq.mpr
    exact add_left_cancel (a := a₂ (f p))
      (by rw [← t]; abel)
  have alt (v) (hv : v ∉ S) :
      φ (a₁ v) = a₂ (f p) + ψ (a₁ v) ∨ φ (a₁ v) = a₂ (g p) - ψ (a₁ v) := by
    rw [he, ← hp, ← hq]
    exact (h v hv).imp (congrArg a₂) (congrArg a₂)
  have hinj := placeDifference_injective_of_genus_pos q hg
  rcases eq_or_neg_of_cofinite_abel p φ ψ hi _ _ S hs alt with ⟨rfl, h₀⟩ | ⟨h₁, h₀⟩
  · left
    funext v
    apply hinj
    rw [← he, hp v, h₀, zero_add]
  · right
    funext v
    apply hinj
    rw [← he, h₁, hq v, h₀, zero_sub]
    rfl

end AlgebraicCurve.Pic0
