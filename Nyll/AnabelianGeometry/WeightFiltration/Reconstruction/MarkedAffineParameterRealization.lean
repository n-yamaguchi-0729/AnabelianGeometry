/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomParameter
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineIsomEquations
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PolynomialCoefficientSpecialization

/-! # Realizing marked affine isomorphism parameters -/

@[expose] public section

noncomputable section

universe u

open MvPolynomial
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

section CoordinateSpecialization

variable {S V L : Type*} [CommRing S] [Fintype L]

private def coordinatePolynomial (x : V → S) (v : L → V) : MvPolynomial L S :=
  ∑ j, C (x (v j)) * X j

private theorem coordinatePolynomial_aeval {T : Type*} [CommRing T] [Algebra S T]
    (x : V → S) (v : L → V) (y : L → T) :
    aeval y (coordinatePolynomial x v) = ∑ j, x (v j) • y j := by
  simp only [coordinatePolynomial, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]

variable {R D T : Type*} [CommRing R] [CommRing D] [CommRing T]
  [Algebra R D] [Algebra R T] [Algebra S T]

private theorem specialize_coordinate_sum (g : D →ₐ[R] T) (x : V → S)
    (v : L → V) (P : L → MvPolynomial V D) :
    markedParameterEvaluation g x (∑ j, X (v j) * P j) =
      aeval (markedParameterEvaluation g x ∘ P) (coordinatePolynomial x v) := by
  rw [coordinatePolynomial_aeval]
  simp only [map_sum, map_mul, markedParameterEvaluation_X, Function.comp_apply, Algebra.smul_def]

private theorem specialize_coordinate_generators (g : D →ₐ[R] T) (x : V → S)
    (v : L → V) (b : L → D) :
    markedParameterEvaluation g x (∑ j, X (v j) * C (b j)) =
      aeval (g ∘ b) (coordinatePolynomial x v) := by
  rw [specialize_coordinate_sum]
  have h : markedParameterEvaluation g x ∘ (fun j => C (b j)) = g ∘ b := by
    funext j
    exact markedParameterEvaluation_C g x (b j)
  rw [h]

private theorem specialize_inverse_equation (g : D →ₐ[R] T) (x : V → S)
    (v : L → V) (P : L → MvPolynomial V D) (z : D) (y : L → T)
    (hy : markedParameterEvaluation g x ∘ P = y)
    (h : markedParameterEvaluation g x ((∑ j, X (v j) * P j) - C z) = 0) :
    aeval y (coordinatePolynomial x v) = g z := by
  rw [map_sub, specialize_coordinate_sum, hy, markedParameterEvaluation_C] at h
  exact sub_eq_zero.mp h

variable [Algebra R S] [IsScalarTower R S T]

omit [Fintype L] in
private theorem specialize_relation_equations [DecidableEq (MvPolynomial L S)]
    (g : D →ₐ[R] T) (x : V → S)
    (P : L → MvPolynomial V D) (y : L → T) (hy : markedParameterEvaluation g x ∘ P = y)
    (rel : Finset (MvPolynomial L R))
    (h : ∀ r ∈ rel,
      markedParameterEvaluation g x (eval₂Hom (C.comp (algebraMap R D)) P r) = 0) :
    ∀ r ∈ rel.image (MvPolynomial.map (algebraMap R S)), aeval y r = 0 := by
  intro r hr
  obtain ⟨r₀, hr₀, hrmap⟩ := Finset.mem_image.mp hr
  have hzero := h r₀ hr₀
  rw [markedParameterEvaluation_substitution] at hzero
  change aeval (markedParameterEvaluation g x ∘ P)
    (MvPolynomial.map (algebraMap R S) r₀) = 0 at hzero
  rwa [hy, hrmap] at hzero

omit [IsScalarTower R S T] in
private theorem specialize_marking_equation (g : D →ₐ[R] T) (x : V → S)
    (v : L → V) (b : L → D) (q : D →ₐ[R] R) (q' : T →ₐ[S] S)
    (hq : ∀ z, q' (g z) = algebraMap R S (q z)) (c : R) (c' : S)
    (hc : c' = algebraMap R S c)
    (h : aeval x ((∑ j, X (v j) * C (q (b j))) - C c) = 0) :
    q' (aeval (g ∘ b) (coordinatePolynomial x v)) = c' := by
  apply sub_eq_zero.mp
  rw [coordinatePolynomial_aeval, hc]
  simpa only [map_sum, map_smul, Function.comp_apply, smul_eq_mul, hq,
    map_sub, map_mul, aeval_X, aeval_C] using h

end CoordinateSpecialization

/-- A parameter solution over a test algebra yields the actual marked
isomorphism on the two curve algebras over that test algebra. The bounds and
the presentations are read on the specified scalar extensions. -/
theorem existsUnique_markedAlgEquiv_of_parameter_solution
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
    (ha : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I S →ₐ[S] A'))
    (hb : Function.Surjective (aeval (gB ∘ b) : MvPolynomial J S →ₐ[S] B'))
    (hka : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I S →ₐ[S] A').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R S) '' (↑ra : Set (MvPolynomial I R))))
    (hkb : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J S →ₐ[S] B').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R S) '' (↑rb : Set (MvPolynomial J R))))
    (p' : Marks → A' →ₐ[S] S) (q' : Marks → B' →ₐ[S] S)
    (hp : ∀ m z, p' m (gA z) = algebraMap R S (p m z))
    (hq : ∀ m z, q' m (gB z) = algebraMap R S (q m z))
    (hliA : LinearIndependent S (gA ∘ coeffA.elements))
    (hliB : LinearIndependent S (gB ∘ coeffB.elements))
    (x : MarkedIsomVariable I J → S)
    (hx : ∀ i, aeval x (markedIsomCoefficientEquation a b ra rb p q coeffA coeffB i) = 0) :
    ∃! e : A' ≃ₐ[S] B',
      (∀ i, e (gA (a i)) = ∑ j, x (.inl (i, j)) • gB (b j)) ∧
      (∀ j, e.symm (gB (b j)) = ∑ i, x (.inr (j, i)) • gA (a i)) ∧
      ∀ m, (q' m).comp e.toAlgHom = p' m := by
  classical
  let U (i : I) : MvPolynomial J S := coordinatePolynomial x fun j => .inl (i, j)
  let V (j : J) : MvPolynomial I S := coordinatePolynomial x fun i => .inr (j, i)
  let u (i : I) : B' := aeval (gB ∘ b) (U i)
  let v (j : J) : A' := aeval (gA ∘ a) (V j)
  let F : I → MvPolynomial (MarkedIsomVariable I J) B := markedIsomForwardImage b
  let G : J → MvPolynomial (MarkedIsomVariable I J) A := markedIsomInverseImage a
  have hF : markedParameterEvaluation gB x ∘ F = u :=
    funext fun i => specialize_coordinate_generators gB x (fun j => .inl (i, j)) b
  have hG : markedParameterEvaluation gA x ∘ G = v :=
    funext fun j => specialize_coordinate_generators gA x (fun i => .inr (j, i)) a
  have hA (i : {r // r ∈ rb} ⊕ I) :
      markedParameterEvaluation gA x (markedIsomFirstAlgebraEquation a rb i) = 0 :=
    (markedParameterEvaluation_eq_zero_iff gA x coeffA.elements (coeffA.polynomial i)
      _ (coeffA.expands i) hliA).mpr (fun j => hx (.inl (.inl (i, j))))
  have hB (i : {r // r ∈ ra} ⊕ J) :
      markedParameterEvaluation gB x (markedIsomSecondAlgebraEquation b ra i) = 0 :=
    (markedParameterEvaluation_eq_zero_iff gB x coeffB.elements (coeffB.polynomial i)
      _ (coeffB.expands i) hliB).mpr (fun j => hx (.inl (.inr (i, j))))
  let raS := ra.image (MvPolynomial.map (algebraMap R S))
  let rbS := rb.image (MvPolynomial.map (algebraMap R S))
  have hkaS : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I S →ₐ[S] A').toRingHom =
      Ideal.span (↑raS) := by
    simpa only [raS, Finset.coe_image] using hka
  have hkbS : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J S →ₐ[S] B').toRingHom =
      Ideal.span (↑rbS) := by
    simpa only [rbS, Finset.coe_image] using hkb
  have hRelA : ∀ r ∈ raS, aeval u r = 0 :=
    specialize_relation_equations gB x F u hF ra (fun r hr => hB (.inl ⟨r, hr⟩))
  have hRelB : ∀ r ∈ rbS, aeval v r = 0 :=
    specialize_relation_equations gA x G v hG rb (fun r hr => hA (.inl ⟨r, hr⟩))
  have hVU (i : I) : aeval v (U i) = gA (a i) :=
    specialize_inverse_equation gA x (fun j => .inl (i, j)) G (a i) v hG (hA (.inr i))
  have hUV (j : J) : aeval u (V j) = gB (b j) :=
    specialize_inverse_equation gB x (fun i => .inr (j, i)) F (b j) u hF (hB (.inr j))
  have hmark (m : Marks) (i : I) : q' m (u i) = p' m (gA (a i)) :=
    specialize_marking_equation gB x (fun j => .inl (i, j)) b (q m) (q' m) (hq m)
      (p m (a i)) (p' m (gA (a i))) (hp m (a i)) (hx (.inr (m, i)))
  have hIso := existsUnique_markedAlgEquiv_of_presentation_equations (gA ∘ a) (gB ∘ b)
    raS rbS ha hb hkaS hkbS p' q' u v U V (fun _ => rfl) (fun _ => rfl) hRelA hRelB hVU hUV hmark
  simpa only [u, v, U, V, coordinatePolynomial_aeval, Function.comp_apply]
    using hIso

end AnabelianGeometry.WeightFiltration
