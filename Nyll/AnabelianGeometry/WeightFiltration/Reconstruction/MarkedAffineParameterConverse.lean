/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterRealization

/-! # Every bounded marked coefficient isomorphism defines a parameter point -/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem markedInverseEvaluation_eq_zero
    {R S D E V T : Type u} [CommRing R] [CommRing S] [CommRing D] [CommRing E]
    [Algebra R D] [Algebra R E] [Algebra S E] [Fintype T]
    (g : D →ₐ[R] E) (x : V → S) (index : T → V)
    (P : T → MvPolynomial V D) (u : D) (c : T → E)
    (hp : markedParameterEvaluation g x ∘ P = c)
    (h : (∑ t, x (index t) • c t) = g u) :
    markedParameterEvaluation g x ((∑ t, X (index t) * P t) - C u) = 0 := by
  rw [map_sub, markedParameterEvaluation_C, sub_eq_zero]
  simp only [map_sum, map_mul, markedParameterEvaluation_X]
  simpa only [← hp, Function.comp_apply, Algebra.smul_def] using h

/-- An isomorphism preserving the two bounded-pole spans and the actual
markings satisfies the scalar equations of the original parameter scheme. -/
theorem exists_parameter_solution_of_markedAlgEquiv
    {R S A B A' B' I J Marks C₀ D₀ : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra R S] [Algebra R A] [Algebra R B]
    [Algebra R A'] [Algebra R B'] [Algebra S A'] [Algebra S B']
    [IsScalarTower R S A'] [IsScalarTower R S B']
    [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (p : Marks → A →ₐ[R] R) (q : Marks → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra))
    (gA : A →ₐ[R] A') (gB : B →ₐ[R] B')
    (hRa : ∀ r ∈ ra, aeval (gA ∘ a) (MvPolynomial.map (algebraMap R S) r) = 0)
    (hRb : ∀ r ∈ rb, aeval (gB ∘ b) (MvPolynomial.map (algebraMap R S) r) = 0)
    (p' : Marks → A' →ₐ[S] S) (q' : Marks → B' →ₐ[S] S)
    (hp : ∀ m z, p' m (gA z) = algebraMap R S (p m z))
    (hq : ∀ m z, q' m (gB z) = algebraMap R S (q m z))
    (hliA : LinearIndependent S (gA ∘ coeffA.elements))
    (hliB : LinearIndependent S (gB ∘ coeffB.elements))
    (e : A' ≃ₐ[S] B')
    (hmark : ∀ m, (q' m).comp e.toAlgHom = p' m)
    (hForward : ∀ i, e (gA (a i)) ∈ Submodule.span S (Set.range (gB ∘ b)))
    (hInverse : ∀ j, e.symm (gB (b j)) ∈ Submodule.span S (Set.range (gA ∘ a))) :
    ∃ x : MarkedIsomVariable I J → S,
      (∀ r, aeval x (markedIsomCoefficientEquation a b ra rb p q coeffA coeffB r) = 0) ∧
      (∀ i, e (gA (a i)) = ∑ j, x (.inl (i, j)) • gB (b j)) ∧
      (∀ j, e.symm (gB (b j)) = ∑ i, x (.inr (j, i)) • gA (a i)) := by
  classical
  choose w hw using fun i => (Submodule.mem_span_range_iff_exists_fun S).mp (hForward i)
  choose v hv using fun j => (Submodule.mem_span_range_iff_exists_fun S).mp (hInverse j)
  let x : MarkedIsomVariable I J → S := Sum.elim (fun ij => w ij.1 ij.2) (fun ji => v ji.1 ji.2)
  have hfor (i : I) : e (gA (a i)) = ∑ j, x (.inl (i, j)) • gB (b j) := (hw i).symm
  have hinv (j : J) : e.symm (gB (b j)) = ∑ i, x (.inr (j, i)) • gA (a i) := (hv j).symm
  refine ⟨x, ?_, hfor, hinv⟩
  let H := markedParameterEvaluation gA x
  let J' := markedParameterEvaluation gB x
  have hF : J' ∘ markedIsomForwardImage b = e ∘ (gA ∘ a) := by
    funext i
    change markedParameterEvaluation gB x (markedIsomForwardImage b i) = e (gA (a i))
    rw [hfor]
    simp only [markedIsomForwardImage, map_sum, map_mul, markedParameterEvaluation_X,
      markedParameterEvaluation_C, Algebra.smul_def]
  have hG : H ∘ markedIsomInverseImage a = e.symm ∘ (gB ∘ b) := by
    funext j
    change markedParameterEvaluation gA x (markedIsomInverseImage a j) = e.symm (gB (b j))
    rw [hinv]
    simp only [markedIsomInverseImage, map_sum, map_mul, markedParameterEvaluation_X,
      markedParameterEvaluation_C, Algebra.smul_def]
  have hA (r : {r // r ∈ rb} ⊕ I) : H (markedIsomFirstAlgebraEquation a rb r) = 0 := by
    cases r with
    | inl r =>
      change markedParameterEvaluation gA x
        (eval₂Hom (C.comp (algebraMap R A)) (markedIsomInverseImage a) r.val) = 0
      rw [markedParameterEvaluation_substitution]
      change aeval (H ∘ markedIsomInverseImage a)
        (MvPolynomial.map (algebraMap R S) r.val) = 0
      rw [hG]
      change aeval (fun i => e.symm.toAlgHom (gB (b i)))
        (MvPolynomial.map (algebraMap R S) r.val) = 0
      have hc := MvPolynomial.comp_aeval_apply (f := gB ∘ b) e.symm.toAlgHom
        (MvPolynomial.map (algebraMap R S) r.val)
      rw [hRb r.val r.property, map_zero] at hc
      exact hc.symm
    | inr i =>
      have ht := congrArg e.symm (hfor i)
      simp only [AlgEquiv.symm_apply_apply, map_sum, map_smul] at ht
      exact markedInverseEvaluation_eq_zero gA x (fun j => .inl (i, j))
        (markedIsomInverseImage a) (a i) _ hG ht.symm
  have hB (r : {r // r ∈ ra} ⊕ J) : J' (markedIsomSecondAlgebraEquation b ra r) = 0 := by
    cases r with
    | inl r =>
      change markedParameterEvaluation gB x
        (eval₂Hom (C.comp (algebraMap R B)) (markedIsomForwardImage b) r.val) = 0
      rw [markedParameterEvaluation_substitution]
      change aeval (J' ∘ markedIsomForwardImage b)
        (MvPolynomial.map (algebraMap R S) r.val) = 0
      rw [hF]
      change aeval (fun i => e.toAlgHom (gA (a i)))
        (MvPolynomial.map (algebraMap R S) r.val) = 0
      have hc := MvPolynomial.comp_aeval_apply (f := gA ∘ a) e.toAlgHom
        (MvPolynomial.map (algebraMap R S) r.val)
      rw [hRa r.val r.property, map_zero] at hc
      exact hc.symm
    | inr j =>
      have ht := congrArg e (hinv j)
      simp only [AlgEquiv.apply_symm_apply, map_sum, map_smul] at ht
      exact markedInverseEvaluation_eq_zero gB x (fun i => .inr (j, i))
        (markedIsomForwardImage b) (b j) _ hF ht.symm
  rintro ((⟨r, c⟩ | ⟨r, c⟩) | ⟨m, i⟩)
  · exact (markedParameterEvaluation_eq_zero_iff gA x coeffA.elements (coeffA.polynomial r)
      _ (coeffA.expands r) hliA).mp (hA r) c
  · exact (markedParameterEvaluation_eq_zero_iff gB x coeffB.elements (coeffB.polynomial r)
      _ (coeffB.expands r) hliB).mp (hB r) c
  · have hm := DFunLike.congr_fun (hmark m) (gA (a i))
    change q' m (e (gA (a i))) = p' m (gA (a i)) at hm
    rw [hfor, hp] at hm
    simp only [map_sum, map_smul, hq, smul_eq_mul] at hm
    change aeval x (markedIsomMarkingEquation a b p q (m, i)) = 0
    simpa only [markedIsomMarkingEquation, map_sub, map_mul, map_sum, aeval_X, aeval_C,
      sub_eq_zero] using hm

end AnabelianGeometry.WeightFiltration
