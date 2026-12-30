/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonMarkedEquationDenominators
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedIntegralScalarEquationsOnCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterPermutation
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Finite étale parameters of literal marked isomorphism equations -/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The finite relation list after applying the chosen coefficient map. -/
abbrev markedDeltaCoefficientRelations {R S I : Type} [CommRing R] [CommRing S] [Algebra R S]
    (r : Finset (MvPolynomial I R)) : Finset (MvPolynomial I S) :=
  @Finset.image _ _ (Classical.decEq _) (MvPolynomial.map (algebraMap R S)) r

/-- The inclusion of the original chart functions in their scalar extension. -/
abbrev markedDeltaCoefficientInclusion {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] : A →ₐ[R] S ⊗[R] A :=
  Algebra.TensorProduct.includeRight

/-- Evaluation at the same marking after scalar extension of the chart. -/
def markedDeltaCoefficientMark {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] (p : A →ₐ[R] R) : S ⊗[R] A →ₐ[S] S :=
  ((Algebra.ofId R S).comp p).liftEquiv R S A S

/-- The actual geometric tests for a normalized affine chart presentation.
The two families are the normalized low generators and the bounded higher
coefficient functions on this chart. -/
structure MarkedDeltaGeometricChart
    (R L A G I C Marks : Type) [CommRing R] [Field L] [CommRing A] [CommRing G]
    [Algebra R A] [Algebra R L] [Algebra R G] [Algebra L G]
    (a : I → A) (u : C → A) (r : Finset (MvPolynomial I R)) (p : Marks → A →ₐ[R] R) where
  /-- The scalar map on the original chart functions. -/
  pullback : A →ₐ[R] G
  /-- Evaluation on the geometric chart at the retained marks. -/
  evaluate : Marks → G →ₐ[L] L
  /-- The original generators still generate the geometric chart. -/
  surjective : Function.Surjective (aeval (pullback ∘ a) : MvPolynomial I L →ₐ[L] G)
  /-- The geometric relations are the images of the original relations. -/
  kernel : RingHom.ker (aeval (pullback ∘ a) : MvPolynomial I L →ₐ[L] G).toRingHom =
    Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑r : Set (MvPolynomial I R)))
  /-- The geometric evaluation specializes the retained original mark. -/
  marking : ∀ m z, evaluate m (pullback z) = algebraMap R L (p m z)
  /-- Independence of the normalized generators. -/
  low_independent : LinearIndependent L (pullback ∘ a)
  /-- Independence of the higher pole coefficient functions. -/
  high_independent : LinearIndependent L (pullback ∘ u)
  /-- A bounded infinitesimal marked automorphism is trivial. -/
  rigid : ∀ δ : Derivation L G G,
    (∀ i, δ (pullback (a i)) ∈ Submodule.span L (Set.range (pullback ∘ a))) →
    (∀ m z, evaluate m (δ z) = 0) → δ = 0

private def changeMarkedDeltaGeometricChart
    {R S L A G I C Marks : Type} [CommRing R] [CommRing S] [Field L] [CommRing A] [CommRing G]
    [Algebra R S] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    [Algebra R A] [Algebra R G] [Algebra S G] [Algebra L G]
    [IsScalarTower R S G] [IsScalarTower S L G]
    {a : I → A} {u : C → A} {r : Finset (MvPolynomial I R)} {p : Marks → A →ₐ[R] R}
    (D : MarkedDeltaGeometricChart R L A G I C Marks a u r p) :
    MarkedDeltaGeometricChart S L (S ⊗[R] A) G I C Marks
      (markedDeltaCoefficientInclusion ∘ a) (markedDeltaCoefficientInclusion ∘ u)
      (markedDeltaCoefficientRelations r)
      (markedDeltaCoefficientMark ∘ p) := by
  classical
  let inc : A →ₐ[R] S ⊗[R] A := markedDeltaCoefficientInclusion
  let g : S ⊗[R] A →ₐ[S] G := D.pullback.liftEquiv R S A G
  have hg (z : A) : g (inc z) = D.pullback z := by
    change (D.pullback.liftEquiv R S A G) ((1 : S) ⊗ₜ[R] z) = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
  have ha : g ∘ (inc ∘ a) = D.pullback ∘ a := funext fun i => hg (a i)
  have hu : g ∘ (inc ∘ u) = D.pullback ∘ u := funext fun i => hg (u i)
  have hr : Set.image (MvPolynomial.map (algebraMap S L))
      (↑(markedDeltaCoefficientRelations (S := S) r) : Set (MvPolynomial I S)) =
      MvPolynomial.map (algebraMap R L) '' (↑r : Set (MvPolynomial I R)) := by
    rw [markedDeltaCoefficientRelations, @Finset.coe_image _ _ (Classical.decEq _), Set.image_image]
    apply Set.image_congr' rfl
    intro z
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R S L]
  refine ⟨g, D.evaluate, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    exact D.surjective
  · rw [ha, hr]
    exact D.kernel
  · intro m z
    let f := ((D.evaluate m).restrictScalars S).comp g
    let q := (Algebra.ofId S L).comp (markedDeltaCoefficientMark (p m))
    have hfq : f = q := by
      apply Algebra.TensorProduct.ext_ring
      apply AlgHom.ext
      intro v
      change D.evaluate m (g (inc v)) = algebraMap S L (markedDeltaCoefficientMark (p m) (inc v))
      rw [hg, D.marking]
      change _ = algebraMap S L (((Algebra.ofId R S).comp (p m)).liftEquiv R S A S
        ((1 : S) ⊗ₜ[R] v))
      rw [AlgHom.liftEquiv_tmul, one_smul]
      exact IsScalarTower.algebraMap_apply R S L (p m v)
    exact DFunLike.congr_fun hfq z
  · rw [ha]
    exact D.low_independent
  · rw [hu]
    exact D.high_independent
  · intro δ hLow hMark
    apply D.rigid δ _ hMark
    intro i
    have hi : δ ((g ∘ (inc ∘ a)) i) ∈ Submodule.span L (Set.range (g ∘ (inc ∘ a))) := hLow i
    rwa [ha] at hi

/-- The literal parameter quotient for a fixed matching is finite étale over the generic field. -/
theorem literalMarkedDelta_finiteEtale
    {R S K L A B GA GB I J CA CB MA MB : Type}
    [CommRing R] [CommRing S] [Field K] [Field L] [IsAlgClosed L]
    [CommRing A] [CommRing B] [CommRing GA] [CommRing GB]
    [Algebra R S] [Algebra R L] [Algebra S K] [Algebra S L] [Algebra K L]
    [IsScalarTower R S L] [IsScalarTower S K L]
    [Algebra R A] [Algebra R B] [Algebra R GA] [Algebra R GB] [Algebra L GA] [Algebra L GB]
    [IsScalarTower R L GA] [IsScalarTower R L GB]
    [Fintype I] [Fintype J] [Fintype CA] [Fintype CB] [Finite MA] [Finite MB]
    (a : I → A) (b : J → B) (u : CA → A) (v : CB → B)
    (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    (p : MA → A →ₐ[R] R) (q : MB → B →ₐ[R] R) (ν : MA ≃ MB)
    (GAdata : MarkedDeltaGeometricChart R L A GA I CA MA a u ra p)
    (GBdata : MarkedDeltaGeometricChart R L B GB J CB MB b v rb q)
    (cA : MarkedIsomEquationCoefficients (R := S) (C₀ := CA)
      (markedIsomFirstAlgebraEquation (markedDeltaCoefficientInclusion ∘ a)
        (markedDeltaCoefficientRelations rb)))
    (cB : MarkedIsomEquationCoefficients (R := S) (C₀ := CB)
      (markedIsomSecondAlgebraEquation (markedDeltaCoefficientInclusion ∘ b)
        (markedDeltaCoefficientRelations ra)))
    (hcA : cA.elements = markedDeltaCoefficientInclusion ∘ u)
    (hcB : cB.elements = markedDeltaCoefficientInclusion ∘ v) :
    let D := BoundedMarkedIsomParameterRing
      (markedDeltaCoefficientInclusion ∘ a) (markedDeltaCoefficientInclusion ∘ b)
      (markedDeltaCoefficientRelations ra) (markedDeltaCoefficientRelations rb)
      (markedDeltaCoefficientMark ∘ p) (markedDeltaCoefficientMark ∘ q ∘ ν) cA cB
    Module.Finite K (K ⊗[S] D) ∧ Algebra.Etale K (K ⊗[S] D) := by
  let : Fintype MA := Fintype.ofFinite MA
  let : Fintype MB := Fintype.ofFinite MB
  let : Algebra S GA := ((algebraMap L GA).comp (algebraMap S L)).toAlgebra
  let : Algebra S GB := ((algebraMap L GB).comp (algebraMap S L)).toAlgebra
  let : IsScalarTower S L GA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower S L GB := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R S GA := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R L GA, IsScalarTower.algebraMap_apply R S L]
    rfl
  let : IsScalarTower R S GB := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R L GB, IsScalarTower.algebraMap_apply R S L]
    rfl
  let A' := changeMarkedDeltaGeometricChart (S := S) GAdata
  let B' := changeMarkedDeltaGeometricChart (S := S) GBdata
  have hA : LinearIndependent L (A'.pullback ∘ cA.elements) := hcA.symm ▸ A'.high_independent
  have hB : LinearIndependent L (B'.pullback ∘ cB.elements) := hcB.symm ▸ B'.high_independent
  exact boundedMarkedParameterTensor_finiteEtale_forMarkEquiv (K := K)
    (markedDeltaCoefficientInclusion ∘ a) (markedDeltaCoefficientInclusion ∘ b)
    (markedDeltaCoefficientRelations ra) (markedDeltaCoefficientRelations rb)
    (markedDeltaCoefficientMark ∘ p) (markedDeltaCoefficientMark ∘ q) cA cB
    A'.pullback B'.pullback A'.surjective B'.surjective A'.kernel B'.kernel
    A'.evaluate B'.evaluate A'.marking B'.marking A'.low_independent B'.low_independent
    hA hB A'.rigid B'.rigid ν

/-- Clear the denominators of the literal chart equations for the entire
finite family at one common coefficient stage. The coefficient families
retain the images of their original normalized higher functions. -/
theorem exists_fg_literalMarkedDeltaCoefficients
    (K : Type) [Field K]
    (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    {P : Type} [Finite P] (A B AK BK I J CA CB : P → Type)
    [∀ τ, CommRing (A τ)] [∀ τ, CommRing (B τ)]
    [∀ τ, CommRing (AK τ)] [∀ τ, CommRing (BK τ)]
    [∀ τ, Algebra R (A τ)] [∀ τ, Algebra R (B τ)]
    [algRAK : ∀ τ, Algebra R (AK τ)] [algRBK : ∀ τ, Algebra R (BK τ)]
    [algKAK : ∀ τ, Algebra K (AK τ)] [algKBK : ∀ τ, Algebra K (BK τ)]
    [towerAK : ∀ τ, @IsScalarTower R K (AK τ)
      (inferInstance : Algebra R K).toSMul (algKAK τ).toSMul (algRAK τ).toSMul]
    [towerBK : ∀ τ, @IsScalarTower R K (BK τ)
      (inferInstance : Algebra R K).toSMul (algKBK τ).toSMul (algRBK τ).toSMul]
    [∀ τ, Fintype (I τ)] [∀ τ, Fintype (J τ)] [∀ τ, Fintype (CA τ)] [∀ τ, Fintype (CB τ)]
    (a : ∀ τ, I τ → A τ) (b : ∀ τ, J τ → B τ)
    (ra : ∀ τ, Finset (MvPolynomial (I τ) R)) (rb : ∀ τ, Finset (MvPolynomial (J τ) R))
    (u : ∀ τ, CA τ → A τ) (v : ∀ τ, CB τ → B τ)
    (gA : ∀ τ, A τ →ₐ[R] AK τ) (gB : ∀ τ, B τ →ₐ[R] BK τ)
    (hInjectA : ∀ τ, Function.Injective (gA τ)) (hInjectB : ∀ τ, Function.Injective (gB τ))
    (hSpanA : ∀ τ e d, gA τ ((markedIsomFirstAlgebraEquation (a τ) (rb τ) e).coeff d) ∈
      Submodule.span K (Set.range (gA τ ∘ u τ)))
    (hSpanB : ∀ τ e d, gB τ ((markedIsomSecondAlgebraEquation (b τ) (ra τ) e).coeff d) ∈
      Submodule.span K (Set.range (gB τ ∘ v τ))) :
    ∃ (S : Subalgebra ℤ K) (hRS : R ≤ S), S.FG ∧ IsFractionRing S K ∧
      let _ : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
      ∃ (cA : ∀ τ, MarkedIsomEquationCoefficients (R := S) (C₀ := CA τ)
          (markedIsomFirstAlgebraEquation
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := A τ) ∘ a τ)
            (markedDeltaCoefficientRelations (S := ↥S) (rb τ))))
        (cB : ∀ τ, MarkedIsomEquationCoefficients (R := S) (C₀ := CB τ)
          (markedIsomSecondAlgebraEquation
            (markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := B τ) ∘ b τ)
            (markedDeltaCoefficientRelations (S := ↥S) (ra τ)))),
        (∀ τ, (cA τ).elements =
          markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := A τ) ∘ u τ) ∧
        (∀ τ, (cB τ).elements =
          markedDeltaCoefficientInclusion (R := R) (S := ↥S) (A := B τ) ∘ v τ) := by
  classical
  choose r hr hCoeffs using fun τ : P =>
    @exists_denominator_markedScalarEquations_on_charts R K (A τ) (B τ) (AK τ) (BK τ)
      (I τ) (J τ) (CA τ) (CB τ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (towerAK τ) (towerBK τ) _ _ _ _ (a τ) (b τ) (ra τ) (rb τ) (u τ) (v τ)
      (gA τ) (gB τ) (hInjectA τ) (hInjectB τ) (hSpanA τ) (hSpanB τ)
  obtain ⟨S, hRS, hS, hFracS, hUnits⟩ :=
    exists_fg_overring_inverting_markedEquationDenominators K R hR r hr
  refine ⟨S, hRS, hS, hFracS, ?_⟩
  intro algRS
  choose cA cB hcA hcB using fun τ : P =>
    hCoeffs τ S (S ⊗[R] A τ) (S ⊗[R] B τ)
      markedDeltaCoefficientInclusion markedDeltaCoefficientInclusion (hUnits τ)
  exact ⟨cA, cB, hcA, hcB⟩

end AnabelianGeometry.WeightFiltration
