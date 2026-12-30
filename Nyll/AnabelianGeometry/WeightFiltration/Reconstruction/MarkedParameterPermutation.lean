/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterGenericFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterConverse

/-! # Parameter algebras for each permutation of the marks -/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u

variable {R A B I J M N C₀ D₀ : Type u}
  [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
  (a : I → A) (b : J → B) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
  (p : M → A →ₐ[R] R) (q : N → B →ₐ[R] R)
  (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
    (markedIsomFirstAlgebraEquation a rb))
  (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
    (markedIsomSecondAlgebraEquation b ra))

/-- Changing the permutation only changes which marked values are compared.
The same chart equations and bounded derivation rigidity give finite étale
actual generic parameter algebras for every matching of the labels. -/
theorem boundedMarkedParameterTensor_finiteEtale_forMarkEquiv
    {K L A' B' : Type u} [Field K] [Field L] [IsAlgClosed L] [CommRing A'] [CommRing B']
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra R A'] [Algebra R B'] [Algebra L A'] [Algebra L B']
    [IsScalarTower R L A'] [IsScalarTower R L B']
    (gA : A →ₐ[R] A') (gB : B →ₐ[R] B')
    (ha : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I L →ₐ[L] A'))
    (hb : Function.Surjective (aeval (gB ∘ b) : MvPolynomial J L →ₐ[L] B'))
    (hka : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I L →ₐ[L] A').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑ra : Set (MvPolynomial I R))))
    (hkb : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J L →ₐ[L] B').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑rb : Set (MvPolynomial J R))))
    (p' : M → A' →ₐ[L] L) (q' : N → B' →ₐ[L] L)
    (hp : ∀ m z, p' m (gA z) = algebraMap R L (p m z))
    (hq : ∀ m z, q' m (gB z) = algebraMap R L (q m z))
    (hliA : LinearIndependent L (gA ∘ a)) (hliB : LinearIndependent L (gB ∘ b))
    (hcA : LinearIndependent L (gA ∘ coeffA.elements))
    (hcB : LinearIndependent L (gB ∘ coeffB.elements))
    (hDerA : ∀ δ : Derivation L A' A',
      (∀ i, δ (gA (a i)) ∈ Submodule.span L (Set.range (gA ∘ a))) →
      (∀ m z, p' m (δ z) = 0) → δ = 0)
    (hDerB : ∀ δ : Derivation L B' B',
      (∀ j, δ (gB (b j)) ∈ Submodule.span L (Set.range (gB ∘ b))) →
      (∀ m z, q' m (δ z) = 0) → δ = 0)
    (ν : M ≃ N) :
    let D := BoundedMarkedIsomParameterRing a b ra rb p (q ∘ ν) coeffA coeffB
    Module.Finite K (K ⊗[R] D) ∧ Algebra.Etale K (K ⊗[R] D) := by
  let qν := q ∘ ν
  let q'ν := q' ∘ ν
  have hqν (m : M) (z : B) : q'ν m (gB z) = algebraMap R L (qν m z) := hq (ν m) z
  have hDerBν (δ : Derivation L B' B')
      (hBound : ∀ j, δ (gB (b j)) ∈ Submodule.span L (Set.range (gB ∘ b)))
      (hMarks : ∀ m z, q'ν m (δ z) = 0) : δ = 0 := by
    apply hDerB δ hBound
    intro m z
    obtain ⟨m₀, rfl⟩ := ν.surjective m
    exact hMarks m₀ z
  exact markedParameter_finite_etale_of_geometric_dualNumber_solution_constant
    (K := K) (L := L) (markedIsomCoefficientEquation a b ra rb p qν coeffA coeffB)
    (boundedMarkedParameter_geometricSolution_eq_constant (K := L)
      a b ra rb p qν coeffA coeffB gA gB ha hb hka hkb p' q'ν hp hqν
      hliA hliB hcA hcB hDerA hDerBν)

/-- A residue isomorphism of the marked charts gives a point of the parameter
algebra for its actual permutation. The point recovers both coordinate maps
on the literal specialized generators. -/
theorem exists_markedParameterPoint_of_residueMarkEquiv
    {k A' B' : Type u} [Field k] [CommRing A'] [CommRing B']
    [Algebra R k] [Algebra R A'] [Algebra R B'] [Algebra k A'] [Algebra k B']
    [IsScalarTower R k A'] [IsScalarTower R k B']
    (gA : A →ₐ[R] A') (gB : B →ₐ[R] B')
    (hRa : ∀ r ∈ ra, aeval (gA ∘ a) (MvPolynomial.map (algebraMap R k) r) = 0)
    (hRb : ∀ r ∈ rb, aeval (gB ∘ b) (MvPolynomial.map (algebraMap R k) r) = 0)
    (p' : M → A' →ₐ[k] k) (q' : N → B' →ₐ[k] k)
    (hp : ∀ m z, p' m (gA z) = algebraMap R k (p m z))
    (hq : ∀ m z, q' m (gB z) = algebraMap R k (q m z))
    (hliA : LinearIndependent k (gA ∘ coeffA.elements))
    (hliB : LinearIndependent k (gB ∘ coeffB.elements))
    (ν : M ≃ N) (e : A' ≃ₐ[k] B')
    (hmark : ∀ m, (q' (ν m)).comp e.toAlgHom = p' m)
    (hForward : ∀ i, e (gA (a i)) ∈ Submodule.span k (Set.range (gB ∘ b)))
    (hInverse : ∀ j, e.symm (gB (b j)) ∈ Submodule.span k (Set.range (gA ∘ a))) :
    let equations := markedIsomCoefficientEquation a b ra rb p (q ∘ ν) coeffA coeffB
    let D := MvPolynomial (MarkedIsomVariable I J) R ⧸ markedIsomEquationIdeal equations
    let coordinates := markedIsomQuotientAlgHomEquiv equations k
    ∃ u : D →ₐ[R] k,
      (∀ i, e (gA (a i)) = ∑ j, (coordinates u).val (.inl (i, j)) • gB (b j)) ∧
      (∀ j, e.symm (gB (b j)) = ∑ i, (coordinates u).val (.inr (j, i)) • gA (a i)) := by
  intro equations D coordinates
  obtain ⟨x, hx, hF, hI⟩ := exists_parameter_solution_of_markedAlgEquiv
    a b ra rb p (q ∘ ν) coeffA coeffB gA gB hRa hRb p' (q' ∘ ν)
    hp (fun m z => hq (ν m) z) hliA hliB e hmark hForward hInverse
  refine ⟨coordinates.symm ⟨x, hx⟩, ?_⟩
  rw [coordinates.apply_symm_apply]
  exact ⟨hF, hI⟩

end AnabelianGeometry.WeightFiltration
