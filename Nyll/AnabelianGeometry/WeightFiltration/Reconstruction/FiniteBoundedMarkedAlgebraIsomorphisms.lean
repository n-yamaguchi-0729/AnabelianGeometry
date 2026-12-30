/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterConverse
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterGenericFiniteEtale
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Finiteness of the marked isomorphisms represented by bounded equations -/

public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The actual finite parameter algebra bounds the set of marked isomorphisms
preserving the two specified complete bounded-pole spaces. -/
theorem finite_markedAlgEquiv_of_finite_parameterAlgebra
    {R S A B A' B' I J Marks C₀ D₀ : Type u}
    [CommRing R] [Field S] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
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
    (ha : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I S →ₐ[S] A')) :
    let equations := markedIsomCoefficientEquation a b ra rb p q coeffA coeffB
    let D := MvPolynomial (MarkedIsomVariable I J) R ⧸ markedIsomEquationIdeal equations
    Module.Finite S (S ⊗[R] D) →
    Finite {e : A' ≃ₐ[S] B' //
      (∀ m, (q' m).comp e.toAlgHom = p' m) ∧
      (∀ i, e (gA (a i)) ∈ Submodule.span S (Set.range (gB ∘ b))) ∧
      (∀ j, e.symm (gB (b j)) ∈ Submodule.span S (Set.range (gA ∘ a)))} := by
  classical
  intro equations D hD
  let : Module.Finite S (S ⊗[R] D) := hD
  let Points := (S ⊗[R] D) →ₐ[S] S
  let solutions := markedParameterScalarExtensionPoints (L := S) (S := S) equations
  have hPoints : Finite Points := inferInstanceAs (Finite ((S ⊗[R] D) →ₐ[S] S))
  let Equivalences := {e : A' ≃ₐ[S] B' //
    (∀ m, (q' m).comp e.toAlgHom = p' m) ∧
    (∀ i, e (gA (a i)) ∈ Submodule.span S (Set.range (gB ∘ b))) ∧
    (∀ j, e.symm (gB (b j)) ∈ Submodule.span S (Set.range (gA ∘ a)))}
  have hSol (e : Equivalences) := exists_parameter_solution_of_markedAlgEquiv
    a b ra rb p q coeffA coeffB gA gB hRa hRb p' q' hp hq hliA hliB
    e.val e.property.1 e.property.2.1 e.property.2.2
  choose x hx hForward _ using hSol
  let embed (e : Equivalences) : Points := solutions.symm ⟨x e, hx e⟩
  refine Finite.of_injective embed ?_
  intro e f he
  have hxf : x e = x f := congrArg Subtype.val (solutions.symm.injective he)
  have heq : e.val.toAlgHom.comp (aeval (gA ∘ a)) = f.val.toAlgHom.comp (aeval (gA ∘ a)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X]
    change e.val (gA (a i)) = f.val (gA (a i))
    exact (hForward e i).trans (hxf.symm ▸ (hForward f i).symm)
  apply Subtype.ext
  ext z
  obtain ⟨P, rfl⟩ := ha z
  exact DFunLike.congr_fun heq P

end AnabelianGeometry.WeightFiltration
