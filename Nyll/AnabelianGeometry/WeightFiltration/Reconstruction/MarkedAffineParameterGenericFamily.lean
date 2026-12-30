/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterGeometricTangent
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterGenericFiniteEtale
public import Nyll.SchemeTheory.FiniteEtale.Algebra.FiniteEtaleSplittingField
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The literal generic family of bounded marked isomorphisms -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A finite étale scalar-extended algebra gives the literal finite étale
scheme over its generic field, with the specified projection of the pullback. -/
private theorem finiteEtale_affineParameter_of_finite_etale_tensor
    {R K D : Type u} [CommRing R] [Field K] [CommRing D] [Algebra R K] [Algebra R D]
    (hFinite : Module.Finite K (K ⊗[R] D)) (hEtale : Algebra.Etale K (K ⊗[R] D)) :
    IsFinite (Spec.algebraMap K (K ⊗[R] D)) ∧ Etale (Spec.algebraMap K (K ⊗[R] D)) ∧
      ∃ e : pullback (Spec.algebraMap R K) (Spec.algebraMap R D) ≅ Spec (.of (K ⊗[R] D)),
        e.hom ≫ Spec.algebraMap K (K ⊗[R] D) = pullback.fst _ _ := by
  refine ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hFinite),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hEtale),
    pullbackSpecIso R K D, ?_⟩
  exact pullbackSpecIso_hom_fst' R K D

/-- Geometric bounded-derivation rigidity makes the original affine
parameter scheme finite étale on its literal generic fiber. -/
theorem boundedMarkedParameter_genericFamily_finiteEtale
    {R K L A B A' B' I J Marks C₀ D₀ : Type u}
    [CommRing R] [Field K] [Field L] [IsAlgClosed L]
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
    [Algebra L A'] [Algebra L B'] [IsScalarTower R L A'] [IsScalarTower R L B']
    [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (p : Marks → A →ₐ[R] R) (q : Marks → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra))
    (gA : A →ₐ[R] A') (gB : B →ₐ[R] B')
    (ha : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I L →ₐ[L] A'))
    (hb : Function.Surjective (aeval (gB ∘ b) : MvPolynomial J L →ₐ[L] B'))
    (hka : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I L →ₐ[L] A').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑ra : Set (MvPolynomial I R))))
    (hkb : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J L →ₐ[L] B').toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑rb : Set (MvPolynomial J R))))
    (p' : Marks → A' →ₐ[L] L) (q' : Marks → B' →ₐ[L] L)
    (hp : ∀ m z, p' m (gA z) = algebraMap R L (p m z))
    (hq : ∀ m z, q' m (gB z) = algebraMap R L (q m z))
    (hliA : LinearIndependent L (gA ∘ a)) (hliB : LinearIndependent L (gB ∘ b))
    (hliCoeffsA : LinearIndependent L (gA ∘ coeffA.elements))
    (hliCoeffsB : LinearIndependent L (gB ∘ coeffB.elements))
    (hDerA : ∀ δ : Derivation L A' A',
      (∀ i, δ (gA (a i)) ∈ Submodule.span L (Set.range (gA ∘ a))) →
        (∀ m z, p' m (δ z) = 0) → δ = 0)
    (hDerB : ∀ δ : Derivation L B' B',
      (∀ j, δ (gB (b j)) ∈ Submodule.span L (Set.range (gB ∘ b))) →
        (∀ m z, q' m (δ z) = 0) → δ = 0) :
    let D := BoundedMarkedIsomParameterRing a b ra rb p q coeffA coeffB
    let f := boundedMarkedIsomParameterToBase a b ra rb p q coeffA coeffB
    IsFinite (Spec.algebraMap K (K ⊗[R] D)) ∧ Etale (Spec.algebraMap K (K ⊗[R] D)) ∧
      ∃ e : pullback (Spec.algebraMap R K) f ≅ Spec (.of (K ⊗[R] D)),
        e.hom ≫ Spec.algebraMap K (K ⊗[R] D) = pullback.fst _ _ := by
  intro D f
  have ht := boundedMarkedParameter_geometricSolution_eq_constant (K := L)
    a b ra rb p q coeffA coeffB gA gB ha hb hka hkb p' q' hp hq hliA hliB
    hliCoeffsA hliCoeffsB hDerA hDerB
  obtain ⟨hFinite, hEtale⟩ :=
    markedParameter_finite_etale_of_geometric_dualNumber_solution_constant (K := K) (L := L)
      (markedIsomCoefficientEquation a b ra rb p q coeffA coeffB) ht
  exact finiteEtale_affineParameter_of_finite_etale_tensor (R := R) (K := K) (D := D)
    hFinite hEtale

/-- The split generic algebra is over the original coefficient ring. The
splitting field is finite separable over the specified generic field. -/
theorem exists_finite_separable_splitField_of_affineParameter
    {R K D : Type u} [CommRing R] [Field K] [CommRing D] [Algebra R K] [Algebra R D]
    [Module.Finite K (K ⊗[R] D)] [Algebra.Etale K (K ⊗[R] D)] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
      (_ : Module.Finite K L) (_ : Algebra.IsSeparable K L),
      let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
      Algebra.IsFiniteSplit L (L ⊗[R] D) := by
  obtain ⟨L, _, _, _, _, hSplit⟩ :=
    Algebra.IsFiniteSplit.exists_finite_separable_splittingField K (K ⊗[R] D)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro scalarAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsFiniteSplit L (L ⊗[K] (K ⊗[R] D)) := hSplit
  exact Algebra.IsFiniteSplit.of_algEquiv (Algebra.TensorProduct.cancelBaseChange R K L L D)

end AnabelianGeometry.WeightFiltration
