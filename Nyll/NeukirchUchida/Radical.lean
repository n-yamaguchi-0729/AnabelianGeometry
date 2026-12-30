/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gluing
public import Nyll.NeukirchUchida.Kummer

/-!
# Matching the actions on radicals

At each finite level we compare the exponents describing the two actions on
roots. The primitive roots of unity may depend on the chosen radical.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- Every radical of `x` admits a radical of `y` with matching action exponents over `H`. -/
def RadicalMatch (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K))
    (x : B) (y : A) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ u : B, u ^ n = x →
    ∃ (v : A) (r : B) (s : A), v ^ n = y ∧ IsPrimitiveRoot r n ∧ IsPrimitiveRoot s n ∧
      ∀ g : Gal(A/K), g ∈ H → ∀ i : ℕ, φ g u = r ^ i * u → g v = s ^ i * v

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {J : OpenSubgroup Gal(A/K)} {x : B} {y : A}

/-- Matching is preserved when passing to a smaller open subgroup. -/
theorem RadicalMatch.mono (m : RadicalMatch φ J x y) {H : OpenSubgroup Gal(A/K)}
    (hHJ : H ≤ J) : RadicalMatch φ H x y := by
  intro n hn u hu
  obtain ⟨v, r, s, hv, hr, hs, h⟩ := m n hn u hu
  exact ⟨v, r, s, hv, hr, hs, fun g hg ↦ h g (hHJ hg)⟩

/-- Translate the roots and the primitive roots together, conjugating the subgroup. -/
theorem RadicalMatch.translate (m : RadicalMatch φ J x y) (g : Gal(A/K))
    {H : OpenSubgroup Gal(A/K)} (hHJ : ∀ t ∈ H, g⁻¹ * t * g ∈ J) :
    RadicalMatch φ H (φ g x) (g y) := by
  intro n hn u hu
  obtain ⟨u, rfl⟩ := (φ g).surjective u
  rw [← map_pow, (φ g).injective.eq_iff] at hu
  obtain ⟨v, r, s, hv, hr, hs, h⟩ := m n hn u hu
  refine ⟨g v, φ g r, g s, by rw [← map_pow, hv], hr.map_of_injective (φ g).injective,
    hs.map_of_injective g.injective, ?_⟩
  intro t ht i hi
  have hmul : g * (g⁻¹ * t * g) = t * g := by rw [← mul_assoc, mul_inv_cancel_left]
  have hu' : φ (g⁻¹ * t * g) u = r ^ i * u := by
    apply (φ g).injective
    rw [← AlgEquiv.mul_apply, ← map_mul, hmul, map_mul, AlgEquiv.mul_apply, hi, map_mul, map_pow]
  have hv' := congrArg g (h _ (hHJ t ht) i hu')
  rwa [← AlgEquiv.mul_apply, hmul, AlgEquiv.mul_apply, map_mul, map_pow] at hv'

/-- A field isomorphism realizing the prescribed group isomorphism matches all radicals. -/
theorem radicalMatch_of_realization [CharZero L] [IsAlgClosure L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)
    (h : ∀ g : Gal(A/K), ∀ x : B, φ g x = e.symm (g (e x)))
    (H : OpenSubgroup Gal(A/K)) (x : imageFixedField φ H) : RadicalMatch φ H x (e x) := by
  intro n hn u hu
  have : NeZero n := ⟨hn⟩
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  obtain ⟨r, hr⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot B n
  refine ⟨e u, r, e r, by rw [← map_pow, hu], hr, hr.map_of_injective e.injective, ?_⟩
  intro g _ i hi
  rw [← e.eq_symm_apply.mp (h g u), hi, map_mul, map_pow]

end Nyll.NeukirchUchida
