/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.FrobeniusSubfield
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Relrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.CharP.Algebra

/-!
# Exists Unique p Digits of transcendental
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.ExistsUnique_pDigits_of_transcendental

noncomputable section

open AlgebraicCurve

private theorem digits_unique {M : Type*} [Field M] (p : ℕ) [Fact p.Prime] [CharP M p]
    (t : M) (htp : ∀ a : M, a ^ p ≠ t) (g : M) (a b : Fin p → M)
    (ha : g = ∑ i : Fin p, a i ^ p * t ^ (i : ℕ))
    (hb : g = ∑ i : Fin p, b i ^ p * t ^ (i : ℕ)) : b = a := by
    let e := frobeniusRingEquivRange M p
    have rel : ∑ i : Fin p, e (b i) • t ^ (i : ℕ) =
        ∑ i : Fin p, e (a i) • t ^ (i : ℕ) := hb.symm.trans ha
    have eq := (Fintype.linearIndependent_iffₛ.mp (linearIndependent_pow_over_frobenius p htp))
      (e ∘ b) (e ∘ a) rel
    exact funext fun i => e.injective (eq i)

theorem _root_.AlgebraicCurve.existsUnique_pDigits_of_transcendental {K M : Type*} [Field K] [Field
  M] [Algebra K M]
    [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (t : M) (htr : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set M)) M] (htp : ∀ a : M, a ^ p ≠ t)
    (g : M) :
    ∃! a : Fin p → M, g = ∑ i : Fin p, a i ^ p * t ^ (i : ℕ) :=
  by
    have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
    have degree := finrank_frobeniusSubfield_eq_of_transcendental p t htr
    obtain ⟨a, ha⟩ := pDigits_exists_of_finrank_eq p degree htp g
    refine ⟨a, ha, ?_⟩
    intro b hb
    exact digits_unique p t htp g a b ha hb

end
end AlgebraicCurves.Places.Proofs.ExistsUnique_pDigits_of_transcendental
end ProofImplementation
