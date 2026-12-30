/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Rational.RatFuncPairSquareMap
public import Nyll.EtaleFundamentalGroups.Kummer.Obstructions.LocalDerivative
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The original cyclic root algebra in the rational coordinate

For every positive m, the original quotient by Z^m-X is the rational function field in Z.
Eisenstein at the polynomial prime X supplies irreducibility. The equivalence retains the
actual root and the exact coefficient embedding. This generalizes the existing
square-coordinate construction needed for cyclic covers.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve Polynomial
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

/-- The actual rational-function substitution X ↦ X^m, for positive m. -/
def ratFuncPowerHom (k : Type) [Field k] (m : ℕ) (hm : 0 < m) :
    RatFunc k →ₐ[k] RatFunc k :=
  (IntermediateField.adjoin k ({(RatFunc.X : RatFunc k) ^ m} : Set (RatFunc k))).val.comp
    (RatFunc.algEquivOfTranscendental ((RatFunc.X : RatFunc k) ^ m)
      (RatFunc.transcendental_X.pow hm)).toAlgHom

/-- The coordinate maps to its original m-th power. -/
@[simp] theorem ratFuncPowerHom_X (k : Type) [Field k] (m : ℕ) (hm : 0 < m) :
    ratFuncPowerHom k m hm RatFunc.X = (RatFunc.X : RatFunc k) ^ m :=
  RatFunc.algEquivOfTranscendental_X ((RatFunc.X : RatFunc k) ^ m)
    (RatFunc.transcendental_X.pow hm)

/-- The power substitution is a finite homomorphism of the actual rational function fields. -/
theorem ratFuncPowerHom_finite (k : Type) [Field k] (m : ℕ) (hm : 0 < m) :
    (ratFuncPowerHom k m hm).toRingHom.Finite := by
  let S := IntermediateField.adjoin k ({(RatFunc.X : RatFunc k) ^ m} : Set (RatFunc k))
  let : IsCurveOver k (RatFunc k) := AlgebraicCurve.instIsCurveOverRatFunc k
  let : Algebra.EssFiniteType (Polynomial k) (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial k))
  let : Algebra.EssFiniteType k (RatFunc k) :=
    Algebra.EssFiniteType.comp k (Polynomial k) (RatFunc k)
  let : FiniteDimensional S (RatFunc k) :=
    IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType
      (RatFunc.transcendental_X.pow hm)
  have hi : S.val.toRingHom.Finite := by
    change Module.Finite S (RatFunc k)
    infer_instance
  exact hi.comp (RatFunc.algEquivOfTranscendental ((RatFunc.X : RatFunc k) ^ m)
    (RatFunc.transcendental_X.pow hm)).toRingEquiv.finite

/-- The original power coefficient embedding is integral. -/
theorem ratFuncPowerHom_isIntegral (k : Type) [Field k] (m : ℕ) (hm : 0 < m) :
    (ratFuncPowerHom k m hm).toRingHom.IsIntegral :=
  (ratFuncPowerHom_finite k m hm).to_isIntegral

/-- Eisenstein proves irreducibility of the actual cyclic root polynomial for every m>0. -/
theorem rationalCyclicPolynomial_irreducible (k : Type) [Field k] (m : ℕ) (hm : 0 < m) :
    Irreducible (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) := by
  simpa only [RatFunc.algebraMap_X] using
    EtaleFundamentalGroups.Kummer.irreducible_X_pow_sub_C_fractionRing_of_prime
      (R := Polynomial k) (K := RatFunc k) (Polynomial.prime_X (R := k)) hm

/-- The actual cyclic quotient is the rational root field, preserving the original root
and its coefficient map. No root-coordinate isomorphism is an input. -/
theorem rationalCyclic_exists_rootCoordinate (k : Type) [Field k] (m : ℕ) (hm : 0 < m) :
    ∃ e : AdjoinRoot (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) ≃ₐ[k]
        RatFunc k,
      e (AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k))) =
        RatFunc.X ∧
      ∀ z : RatFunc k,
        e (AdjoinRoot.of (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) z) =
          ratFuncPowerHom k m hm z := by
  let q : (RatFunc k)[X] := Polynomial.X ^ m - Polynomial.C RatFunc.X
  let : Fact (Irreducible q) := ⟨rationalCyclicPolynomial_irreducible k m hm⟩
  have hroot : q.eval₂ (ratFuncPowerHom k m hm).toRingHom RatFunc.X = 0 := by
    dsimp only [q]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    change RatFunc.X ^ m - ratFuncPowerHom k m hm RatFunc.X = 0
    rw [ratFuncPowerHom_X, sub_self]
  let φ : AdjoinRoot q →ₐ[k] RatFunc k :=
    AdjoinRoot.liftAlgHom q (ratFuncPowerHom k m hm) RatFunc.X hroot
  have hφroot : φ (AdjoinRoot.root q) = RatFunc.X :=
    AdjoinRoot.liftAlgHom_root q (ratFuncPowerHom k m hm) RatFunc.X hroot
  have hX : (RatFunc.X : RatFunc k) ∈ φ.fieldRange := ⟨AdjoinRoot.root q, hφroot⟩
  have hpoly : ∀ a : k[X], algebraMap k[X] (RatFunc k) a ∈ φ.fieldRange := by
    intro a
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add] using φ.fieldRange.add_mem ha hb
    | monomial n c =>
      rw [RatFunc.algebraMap_monomial]
      exact φ.fieldRange.mul_mem (φ.fieldRange.algebraMap_mem c)
        (φ.fieldRange.pow_mem hX n)
  have hsurj : Function.Surjective φ := by
    intro z
    apply (AlgHom.mem_fieldRange (f := φ)).mp
    exact RatFunc.induction_on z
      (fun a b _ => φ.fieldRange.div_mem (hpoly a) (hpoly b))
  refine ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, hφroot, ?_⟩
  intro z
  exact AdjoinRoot.liftAlgHom_of q (ratFuncPowerHom k m hm) RatFunc.X hroot z

/-- The same original cyclic root coordinate over an arbitrary actual function-field chart. -/
theorem rationalCyclic_exists_rootCoordinate_over_chart
    {k F : Type} [Field k] [Field F] (c : RatFunc k ≃+* F)
    (m : ℕ) (hm : 0 < m) :
    ∃ e : AdjoinRoot (Polynomial.X ^ m - Polynomial.C (c RatFunc.X)) ≃+* RatFunc k,
      e (AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C (c RatFunc.X))) = RatFunc.X ∧
      ∀ z : F, e (AdjoinRoot.of (Polynomial.X ^ m - Polynomial.C (c RatFunc.X)) z) =
        ratFuncPowerHom k m hm (c.symm z) := by
  obtain ⟨eR, hroot, hcoeff⟩ := rationalCyclic_exists_rootCoordinate k m hm
  have hq : Associated
      ((Polynomial.X ^ m - Polynomial.C (c RatFunc.X)).map c.symm)
      (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    change Associated (Polynomial.X ^ m - Polynomial.C (c.symm (c RatFunc.X))) _
    rw [c.symm_apply_apply]
  let eC := AdjoinRoot.mapRingEquiv c.symm
    (Polynomial.X ^ m - Polynomial.C (c RatFunc.X))
    (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) hq
  refine ⟨eC.trans eR.toRingEquiv, ?_, ?_⟩
  · change eR (AdjoinRoot.map (c.symm : F →+* RatFunc k) _ _ hq.symm.dvd
        (AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C (c RatFunc.X)))) = RatFunc.X
    rw [AdjoinRoot.map_root]
    exact hroot
  · intro z
    change eR (AdjoinRoot.map (c.symm : F →+* RatFunc k) _ _ hq.symm.dvd
        (AdjoinRoot.of (Polynomial.X ^ m - Polynomial.C (c RatFunc.X)) z)) = _
    rw [AdjoinRoot.map_of]
    exact hcoeff (c.symm z)

end AnabelianGeometry.KummerTheory
