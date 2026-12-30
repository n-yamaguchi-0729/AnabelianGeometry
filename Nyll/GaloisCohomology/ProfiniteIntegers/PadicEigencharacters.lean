/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ProcyclicEigencharacters
public import Nyll.GaloisCohomology.ProfiniteIntegers.RationalCharacterFunctions
public import Nyll.ProCGroups.Abelian.CharacterFrobenius

/-! # Conjugation eigencharacters and the rationalized pullback operator -/

public section

universe u v

open Function
open scoped TensorProduct

namespace ProCGroups.Abelian

attribute [local instance] padicCharacterModule

variable (ℓ : ℕ) [Fact ℓ.Prime] {A : Type u} [Group A] [TopologicalSpace A]
    [CompactSpace A]

local notation "I" => Additive (A →ₜ* Multiplicative ℤ_[ℓ])

/-- Pullback of a rationalized integral character is precomposition
of the corresponding continuous function. -/
theorem rationalCharacterFunction_pullback (u : A →ₜ* A) (x : A)
    (z : ℚ_[ℓ] ⊗[ℤ_[ℓ]] I) :
    (rationalCharacterFunction A ℓ ((padicCharacterPullback ℓ u).baseChange ℚ_[ℓ] z)).val x =
      (rationalCharacterFunction A ℓ z).val (u x) := by
  induction z using TensorProduct.inductionOn with
  | tmul a f =>
    change (rationalCharacterFunction A ℓ
      (a ⊗ₜ[ℤ_[ℓ]] (padicCharacterPullback ℓ u f))).val x = _
    rw [rationalCharacterFunction_tmul, rationalCharacterFunction_tmul]
    rfl
  | add z w hz hw =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hz hw

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : G →* Γ) (hπ : Continuous π) [CompactSpace π.ker]
    (a : G →* ℚ_[ℓ]ˣ) (ha : Continuous (fun g ↦ (a g : ℚ_[ℓ])))
    (haπ : ∀ x : π.ker, a x = 1) (t : G) (ht : Dense (Subgroup.zpowers (π t) : Set Γ))

local notation "V" =>
  TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Additive (π.ker →ₜ* Multiplicative ℤ_[ℓ]))
local notation "C" =>
  ContinuousMonoidHom.ofClass (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.ker t)

include hπ ha haπ ht in
/-- An eigenvector of the single conjugation pullback gives an
eigencharacter on every element of the arithmetic group. -/
theorem nontrivial_normalCharacterSpace_iff_padic_eigenvector :
    Nontrivial (normalCharacterSpace π.ker a) ↔
      ∃ z : V, z ≠ 0 ∧ (padicCharacterPullback ℓ C).baseChange ℚ_[ℓ] z = (a t : ℚ_[ℓ]) • z := by
  let E := rationalCharacterFunction π.ker ℓ
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : normalCharacterSpace π.ker a)
    let F : additiveCharacterSpace π.ker ℚ_[ℓ] := ⟨f.val, normalCharacterSpace_le _ _ f.property⟩
    obtain ⟨z, hz⟩ := E.surjective F
    have hn : z ≠ 0 := by
      intro he
      rw [he, map_zero] at hz
      have hz' := congrArg Subtype.val hz.symm
      exact hf (Subtype.ext hz')
    refine ⟨z, hn, E.injective ?_⟩
    rw [map_smul, hz]
    apply Subtype.ext
    funext x
    refine (rationalCharacterFunction_pullback ℓ C x z).trans ?_
    change (E z).val (C x) = _
    rw [hz]
    exact normalCharacterSpace.conj f t x
  rintro ⟨z, hz, he⟩
  have hw (x : π.ker) : (E z).val (MulAut.conjNormal t x) = (a t : ℚ_[ℓ]) * (E z).val x := by
    have h := (rationalCharacterFunction_pullback ℓ C x z).symm
    rw [he, map_smul] at h
    exact h
  let f : normalCharacterSpace π.ker a :=
    ⟨(E z).val, mem_normalCharacterSpace_of_lift π hπ a ha haπ t ht (E z) hw⟩
  refine ⟨f, 0, fun hf ↦ hz (E.map_eq_zero_iff.mp ?_)⟩
  have hf' := congrArg Subtype.val hf
  exact Subtype.ext hf'

end ProCGroups.Abelian
