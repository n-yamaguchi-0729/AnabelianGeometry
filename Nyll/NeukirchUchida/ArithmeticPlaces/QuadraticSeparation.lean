/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Data.ZMod.Basic
public import Nyll.SawinTotallyRealTowers.MultiquadraticAdjoin

/-!
# Separating square roots by quadratic characters

For a family of independent radicands, adjoining all but one of their square
roots does not produce the missing root. Galois correspondence therefore
supplies an automorphism moving just that root.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open IntermediateField

variable {K A ι : Type*} [Field K] [Field A] [Algebra K A]

/-- Move a single root and fix the others. -/
theorem exists_move_only [CharZero K] [IsGalois K A] [Finite ι]
    (d : ι → K) (α : ι → A) (ha : ∀ i, α i ^ 2 = algebraMap K A (d i))
    (hind : ∀ s : Finset ι, s.Nonempty → ¬ IsSquare (∏ i ∈ s, d i)) (i : ι) :
    ∃ σ : Gal(A/K), σ (α i) ≠ α i ∧ ∀ j, j ≠ i → σ (α j) = α j := by
  classical
  let := Fintype.ofFinite ι
  let L (s : Finset ι) := adjoin K (α '' (s : Set ι))
  have hdeg (s : Finset ι) : Module.finrank K (L s) = 2 ^ s.card :=
    (ClassFieldTower.Sawin.finrank_and_squareClasses_adjoin_independent_squareRoots K A d α
      two_ne_zero s (fun j _ ↦ ha j) (fun t _ ↦ hind t)).1
  let s := Finset.univ.erase i
  have hi : α i ∉ L s := by
    intro hm
    have he : L Finset.univ = L s := by
      apply le_antisymm
      · apply adjoin_le_iff.mpr
        rintro _ ⟨j, _, rfl⟩
        by_cases hj : j = i
        · exact hj.symm ▸ hm
        exact subset_adjoin _ _ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
      exact adjoin.mono _ _ _ (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    have hlt : s.card < (Finset.univ : Finset ι).card :=
      Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ i))
    have hd := hdeg Finset.univ
    rw [he, hdeg] at hd
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) hlt).ne hd
  by_contra! he
  apply hi
  rw [← InfiniteGalois.fixedField_fixingSubgroup (L s), mem_fixedField_iff]
  intro σ hσ
  by_contra hm
  obtain ⟨j, hj, hne⟩ := he σ hm
  exact hne ((mem_fixingSubgroup_iff _ _).mp hσ _
    (subset_adjoin _ _ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩))

/-- The sign of the action on a square root, in additive notation. -/
noncomputable def sign (σ : Gal(A/K)) (z : A) : ZMod 2 := by
  classical
  exact if σ z = z then 0 else 1

@[simp] theorem sign_eq_zero_iff (σ : Gal(A/K)) (z : A) : sign σ z = 0 ↔ σ z = z := by
  simp only [sign, ite_eq_left_iff, one_ne_zero, imp_false, not_not]

theorem sign_mul (σ τ : Gal(A/K)) (z : A) (hs : σ (z ^ 2) = z ^ 2)
    (ht : τ (z ^ 2) = z ^ 2) : sign (σ * τ) z = sign σ z + sign τ z := by
  classical
  rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hs ht
  by_cases hσ : σ z = z
  · have he : σ (τ z) = z ↔ τ z = z :=
      ⟨fun h ↦ σ.injective (h.trans hσ.symm), fun h ↦ by rw [h, hσ]⟩
    simp only [sign, AlgEquiv.mul_apply, ite_eq_left hσ, zero_add]
    exact if_congr he rfl rfl
  by_cases hτ : τ z = z
  · simp only [sign, AlgEquiv.mul_apply, ite_eq_left hτ, add_zero]
    exact if_congr (by rw [hτ]) rfl rfl
  have hστ : σ (τ z) = z := by rw [ht.resolve_left hτ, map_neg, hs.resolve_left hσ, neg_neg]
  simp only [sign, AlgEquiv.mul_apply, hστ, ↓reduceIte, hσ, hτ, ZModModule.add_self]

/-- Changing the square root does not change its quadratic character. -/
theorem sign_conj (σ g : Gal(A/K)) (x y : A) (h : (g⁻¹) (x ^ 2) = y ^ 2) :
    sign (g * σ * g⁻¹) x = sign σ y := by
  have he : (g * σ * g⁻¹) x = x ↔ σ ((g⁻¹) x) = (g⁻¹) x := by
    change g (σ ((g⁻¹) x)) = x ↔ _
    exact g.toEquiv.eq_symm_apply.symm
  rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
  classical
  unfold sign
  refine if_congr (he.trans ?_) rfl rfl
  rcases h with h | h <;> rw [h]
  simp only [map_neg, neg_inj]

end Nyll.NeukirchUchida.ArithmeticPlaces
