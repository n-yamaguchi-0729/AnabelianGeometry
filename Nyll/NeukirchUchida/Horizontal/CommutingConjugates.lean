/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Powers
public import Nyll.NeukirchUchida.Cyclotomic.Conjugation
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Commuting conjugates in an absolute Galois group

If an automorphism fixes roots of unity and commutes with all its conjugates,
the second multiplicative difference of each radical is fixed over the
same finite extension as the original element and its first translate.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {σ : Gal(A/K)}

private theorem fixes_ratio {n : ℕ} (hσ : Fixes σ n) {x y : A}
    (hx : x ≠ 0) (he : y ^ n = x ^ n) : σ (y / x) = y / x :=
  hσ _ (by rw [div_pow, he, div_self (pow_ne_zero _ hx)])

private theorem fixed_difference (g : Gal(A/K)) {n : ℕ} (hσ : Fixes σ n)
    (hc : Commute σ (g * σ * g⁻¹)) {u : A} (hu : u ≠ 0)
    (h₁ : g (u ^ n) = u ^ n) (h₂ : g (σ (u ^ n)) = σ (u ^ n)) :
    g (σ (σ u) * u / σ u ^ 2) = σ (σ u) * u / σ u ^ 2 := by
  let τ := g * σ * g⁻¹
  have ht (x : A) : τ (g x) = g (σ x) := by
    change g (σ (g.symm (g x))) = _
    rw [g.symm_apply_apply]
  have hτ : Fixes τ n := by
    intro z hz
    obtain ⟨x, rfl⟩ := g.surjective z
    rw [ht, hσ x (g.injective (by rw [map_pow, hz, map_one]))]
  have hcomm (x : A) : τ (σ x) = σ (τ x) :=
    DFunLike.congr_fun hc.eq.symm x
  have hσu := (map_ne_zero σ).mpr hu
  have hτu := (map_ne_zero τ).mpr hu
  have hg : τ (g u / u) = g u / u :=
    fixes_ratio hτ hu (by rw [← map_pow, h₁])
  have he : τ u ^ n = σ u ^ n := by
    rw [← map_pow, ← map_pow, ← h₁, ht, h₁, h₂]
  have hs := fixes_ratio hσ hσu he
  have ht' := fixes_ratio hτ hσu he
  rw [map_div₀, ht] at hg
  rw [map_div₀] at hs
  rw [map_div₀, hcomm] at ht'
  have hg' := congrArg τ hg
  rw [map_div₀, ht, map_div₀ τ, ht, hg] at hg'
  have e : g (σ u) = g u / u * τ u := (div_eq_iff hτu).mp hg
  have e' : g (σ (σ u)) = g u / u * τ (τ u) :=
    (div_eq_iff ((map_ne_zero τ).mpr hτu)).mp hg'
  rw [map_div₀, map_mul, map_pow, e', e,
    (div_eq_iff ((map_ne_zero σ).mpr hτu)).mp ht',
    (div_eq_iff ((map_ne_zero σ).mpr hσu)).mp hs]
  have := (map_ne_zero g).mpr hu
  field_simp

variable [CharZero K] [Algebra.EssFiniteType ℚ K] [IsAlgClosure K A]

private theorem geometric_progression (hσ : ∀ n : ℕ, n ≠ 0 → Fixes σ n)
    (hc : ∀ g, Commute σ (g * σ * g⁻¹)) (x : A) :
    σ (σ x) * x = σ x ^ 2 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)]
  let H := MulAction.stabilizer Gal(A/K) x ⊓ MulAction.stabilizer Gal(A/K) (σ x)
  have ho : IsOpen (H : Set Gal(A/K)) :=
    (stabilizer_isOpen_of_isIntegral x).inter (stabilizer_isOpen_of_isIntegral (σ x))
  have : FiniteDimensional K (fixedField H) := finiteDimensional_fixedField_of_isOpen H ho
  have : Algebra.EssFiniteType ℚ (fixedField H) := Algebra.EssFiniteType.comp ℚ K _
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hz : σ x ^ 2 ≠ 0 := pow_ne_zero _ ((map_ne_zero σ).mpr hx)
  have h (n : ℕ) (hn : n ≠ 0) :
      ∃ a : fixedField H, (a : A) ^ n = σ (σ x) * x / σ x ^ 2 := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hn)
    have hu₀ : u ≠ 0 := fun e ↦ hx (by rw [← hu, e, zero_pow hn])
    refine ⟨⟨σ (σ u) * u / σ u ^ 2, (mem_fixedField_iff _ _).mpr fun g hg ↦
      fixed_difference g (hσ n hn) (hc g) hu₀ (by rw [hu]; exact hg.1)
        (by rw [hu]; exact hg.2)⟩, ?_⟩
    change (σ (σ u) * u / σ u ^ 2) ^ n = _
    rw [div_pow, mul_pow, pow_right_comm, ← map_pow, ← map_pow, ← map_pow, hu, map_pow]
  obtain ⟨y, hy⟩ := h 1 one_ne_zero
  rw [pow_one] at hy
  have hy₀ : y ≠ 0 := fun e ↦ div_ne_zero
    (mul_ne_zero ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr hx)) hx) hz
    (hy.symm.trans (congrArg Subtype.val e))
  apply (div_eq_one_iff_eq hz).mp
  rw [← hy]
  suffices y = 1 from congrArg Subtype.val this
  apply eq_one_of_powers hy₀
  intro n hn
  obtain ⟨z, he⟩ := h n hn
  exact ⟨z, Subtype.ext (he.trans hy.symm)⟩

/-- No nonidentity element fixing all roots of unity commutes with all
its conjugates over a finitely generated field of characteristic zero. -/
theorem eq_one_of_commuting_conjugates (hσ : ∀ n : ℕ, n ≠ 0 → Fixes σ n)
    (hc : ∀ g, Commute σ (g * σ * g⁻¹)) : σ = 1 := by
  apply AlgEquiv.ext
  intro x
  have h := geometric_progression hσ hc x
  have h' := geometric_progression hσ hc (x + 1)
  rw [map_add, map_one, map_add, map_one] at h'
  change σ x = x
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination x * h' - (x + 1) * h

end Nyll.NeukirchUchida.Horizontal
