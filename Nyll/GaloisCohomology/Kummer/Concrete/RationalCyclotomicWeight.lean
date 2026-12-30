/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.Kummer.Concrete.FiniteCyclotomicDetection

/-! # Rational cyclotomic weights over finite fields -/

@[expose] public section

universe u v

open Function

namespace KummerTheory

variable (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    (ℓ : ℕ) [Fact ℓ.Prime]

/-- The cyclotomic character with values in the units of the
adic field, in the same coefficient ring as rational H¹. -/
noncomputable def rationalCyclotomicWeight : Gal(K/k) →* ℚ_[ℓ]ˣ :=
  (Units.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom).comp
    ((cyclotomicCharacter K ℓ).comp (MulSemiringAction.toRingAut Gal(K/k) K))

/-- Rational cyclotomic values are continuous. -/
theorem continuous_rationalCyclotomicWeight :
    Continuous (fun g ↦ (rationalCyclotomicWeight k K ℓ g : ℚ_[ℓ])) :=
  (show Continuous (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) from continuous_subtypeVal).comp
    (Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ k K))

/-- Rationalizing does not change the kernel of the cyclotomic character. -/
theorem rationalCyclotomicWeight_eq_one_iff (g : Gal(K/k)) :
    rationalCyclotomicWeight k K ℓ g = 1 ↔ cyclotomicCharacter K ℓ g.toRingEquiv = 1 := by
  constructor
  · intro h
    exact Units.ext (PadicInt.ext (congrArg Units.val h))
  intro h
  exact Units.ext (congrArg (fun u : ℤ_[ℓ]ˣ ↦ (u.val : ℚ_[ℓ])) h)

variable [IsAlgClosed K] [Algebra.IsAlgebraic k K]

/-- The rational weight of the arithmetic Frobenius is exactly
the cardinality of the ground field. -/
theorem rationalCyclotomicWeight_frobenius [Fintype k] (hℓ : IsUnit (ℓ : k)) :
    (rationalCyclotomicWeight k K ℓ
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K) : ℚ_[ℓ]) = Fintype.card k := by
  let g := (FiniteField.frobeniusAlgEquivOfAlgebraic k K).toRingEquiv
  have : NeZero (ℓ : K) := ⟨by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr hℓ.ne_zero⟩
  have hh : (cyclotomicCharacter K ℓ g : ℤ_[ℓ]) = (Fintype.card k : ℤ_[ℓ]) := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (ℓ ^ n)
    let ζ : Kˣ := (hz.isUnit (NeZero.ne _)).unit
    have hζ : IsPrimitiveRoot ζ (ℓ ^ n) := hz.isUnit_unit (NeZero.ne _)
    let a := (cyclotomicCharacter K ℓ g : ℤ_[ℓ]).toZModPow n
    have hroot : (ζ : K) ^ (ℓ ^ n) = 1 := congrArg Units.val hζ.pow_eq_one
    have he : ζ ^ a.val = ζ ^ Fintype.card k :=
      Units.ext (cyclotomicCharacter.spec ℓ g (ζ : K) hroot).symm
    have hmod : a.val ≡ Fintype.card k [MOD ℓ ^ n] := by
      have h := pow_eq_pow_iff_modEq.mp he
      rwa [IsPrimitiveRoot.iff_orderOf.mp hζ] at h
    change a = PadicInt.toZModPow n (Fintype.card k : ℤ_[ℓ])
    rw [map_natCast, ← ZMod.natCast_zmod_val a]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  exact (congrArg (fun a : ℤ_[ℓ] ↦ (a : ℚ_[ℓ])) hh).trans (PadicInt.coe_natCast _)

/-- Every nonidentity automorphism of a finite-field algebraic
closure moves an invertible primary root of unity. -/
theorem exists_rationalCyclotomicWeight_ne_one [Finite k]
    (g : Gal(K/k)) (hg : g ≠ 1) :
    ∃ r : ℕ, ∃ _ : Fact r.Prime, IsUnit (r : k) ∧ rationalCyclotomicWeight k K r g ≠ 1 := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  by_contra! hn
  apply hg
  apply eq_one_of_forall_cyclotomicCharacter p
  intro r hr hpr
  exact (rationalCyclotomicWeight_eq_one_iff k K r g).mp
    (hn r hr (isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime k hr.out hpr)))

end KummerTheory
