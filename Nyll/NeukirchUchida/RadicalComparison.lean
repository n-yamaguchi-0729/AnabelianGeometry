/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Radical

/-!
# Comparing two choices of matching radical actions

The two choices of primitive roots can be aligned by coprime powers. Taking the
ratio of the corresponding radicals then gives a witness in the fixed field.
-/

public section

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure L B]

/-- Two nonzero matches for the same fixed element agree modulo each group
of `n`-th powers up to an exponent invertible modulo `n`. -/
theorem RadicalMatch.compare {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {x : imageFixedField φ H} {y z : fixedField H.toSubgroup}
    (hy : RadicalMatch φ H x y) (hz : RadicalMatch φ H x z)
    (hx : (x : B) ≠ 0) (hny : y ≠ 0) (hnz : z ≠ 0) :
    ∀ n : ℕ, n ≠ 0 → ∃ a : ℕ, a.Coprime n ∧
      ∃ w : fixedField H.toSubgroup, z = w ^ n * y ^ a := by
  intro n hn
  have : NeZero n := ⟨hn⟩
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x : B) (NeZero.pos n)
  have hu₀ : u ≠ 0 := by
    rintro rfl
    exact hx (hu.symm.trans (zero_pow hn))
  obtain ⟨v, r, s, hv, hr, hs, hy'⟩ := hy n hn u hu
  obtain ⟨t, r', s', ht, hr', hs', hz'⟩ := hz n hn u hu
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact hny (Subtype.ext (hv.symm.trans (zero_pow hn)))
  have ht₀ : t ≠ 0 := by
    rintro rfl
    exact hnz (Subtype.ext (ht.symm.trans (zero_pow hn)))
  obtain ⟨b, -, hb, hb'⟩ := hr'.isPrimitiveRoot_iff.mp hr
  obtain ⟨a, -, ha, ha'⟩ := hs.isPrimitiveRoot_iff.mp (hs'.pow_of_coprime b hb)
  have fixed (g : Gal(A/K)) (hg : g ∈ H) : g (t / v ^ a) = t / v ^ a := by
    have hgx : φ g x = x :=
      (mem_fixedField_iff _ _).mp x.property (φ g) ⟨g, hg, rfl⟩
    have hpow : (φ g u / u) ^ n = 1 := by rw [div_pow, ← map_pow, hu, hgx, div_self hx]
    obtain ⟨i, -, hi⟩ := hr.eq_pow_of_pow_eq_one hpow
    have hi₁ := (div_eq_iff hu₀).mp hi.symm
    have hi₂ : φ g u = r' ^ (b * i) * u := by rw [pow_mul, hb', hi₁]
    rw [map_div₀, map_pow, div_eq_div_iff_div_eq_div' (pow_ne_zero _ ((map_ne_zero g).mpr hv₀)) ht₀,
      ← div_pow, hy' g hg i hi₁, hz' g hg _ hi₂, mul_div_cancel_right₀ _ ht₀,
      mul_div_cancel_right₀ _ hv₀, pow_mul, ← ha', pow_right_comm]
  refine ⟨a, ha, ⟨t / v ^ a, (mem_fixedField_iff _ _).mpr fixed⟩, Subtype.ext ?_⟩
  change (z : A) = (t / v ^ a) ^ n * (y : A) ^ a
  rw [← ht, ← hv, pow_right_comm v n a, ← mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ hv₀)]

end Nyll.NeukirchUchida
