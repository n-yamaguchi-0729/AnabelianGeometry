/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeMarkedParameterLiftAtPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterActualResidueCharts
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback

/-! # Paired marked parameter presentations at the original valuation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

section Side

variable {P A Q B I J M : Type}
  [CommRing P] [CommRing A] [Field Q] [CommRing B]
  [Algebra P A] [Algebra A Q] [Algebra P Q] [Algebra P B]
  {X : Scheme} (c : X ⟶ Spec (.of A)) (s : Spec (.of Q) ⟶ Spec (.of A))
  (hScalar : s = Spec.algebraMap A Q)
  (m : M → (Spec (.of A) ⟶ X)) (hm : ∀ t, m t ≫ c = 𝟙 _)
  (pole : M) (n : ℕ) (a : I → B) (rel : Finset (MvPolynomial I P))
  (eval : {t : M // t ≠ pole} → B →ₐ[P] P) (coeff : J → B)

include hScalar in
/-- The second projection on the residue model lies over the residue map. -/
theorem nativeResidueProjection_base :
    pullback.snd s c ≫ c = pullback.fst s c ≫ Spec.algebraMap A Q := by
  rw [← hScalar]
  exact pullback.condition.symm

/-- The presentation of one marked native open chart and its residue chart. -/
@[expose] def HasNativeMarkedDVRParameterSide : Prop :=
  let Y := pullback s c
  let d := pullback.fst s c
  let r := pullback.snd s c
  let mₛ t := chosenPlaceResidueSection s c (m t) (hm t)
  let hmₛ t := (chosenPlaceResidueSection_projections s c (m t) (hm t)).1
  let IA := (m pole).ker ^ n
  let IQ := (mₛ pole).ker ^ n
  let OA := IA.supportComplement
  let OQ := IQ.supportComplement
  let DA := Γ(X, OA)
  let DQ := Γ(Y, OQ)
  let _ : Algebra A DA := algebraOfHom c OA
  let _ : Algebra Q DQ := algebraOfHom d OQ
  let _ : Algebra P DA := ((algebraMap A DA).comp (algebraMap P A)).toAlgebra
  let _ : Module Q Γ(IQ.invModule, ⊤) := moduleSectionsOfHom d IQ.invModule ⊤
  ∃ (hR : OQ ≤ r ⁻¹ᵁ OA)
    (hi : ∀ t : {i : M // i ≠ pole}, ⊤ ≤ (m t.val) ⁻¹ᵁ OA)
    (hiₛ : ∀ t : {i : M // i ≠ pole}, ⊤ ≤ (mₛ t.val) ⁻¹ᵁ OQ)
    (Index : Type) (hI : IQ.IsInvertible) (basis : Module.Basis Index Q Γ(IQ.invModule, ⊤))
    (G : B →ₐ[P] DA),
    let F := affineChartPullbackAlgHom c d r (nativeResidueProjection_base c s hScalar) OA OQ hR
    let pres := (aeval (G ∘ a) : MvPolynomial I A →ₐ[A] DA)
    Function.Surjective pres ∧
    RingHom.ker pres.toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap P A) '' (↑rel : Set (MvPolynomial I P))) ∧
    (∀ (i : {t : M // t ≠ pole}) (z : B),
      affineMarkedSectionEvaluation c (m i.val) (hm i.val) OA (hi i) (G z) =
        algebraMap P A (eval i z)) ∧
    (∀ (i : {t : M // t ≠ pole}) (z : B),
      affineMarkedSectionEvaluation d (mₛ i.val) (hmₛ i.val) OQ (hiₛ i) (F (G z)) =
        algebraMap P Q (eval i z)) ∧
    LinearIndependent A (G ∘ coeff) ∧ LinearIndependent Q (F ∘ G ∘ coeff) ∧
    Submodule.span Q (Set.range (F ∘ G ∘ a)) =
      Submodule.span Q (Set.range (fun j => markedPoleSectionFunction IQ hI (basis j)))

end Side

/-- Two actual parameter presentations give the original open lift from
lifts of the residue points of their common bounded equation ring. -/
theorem exists_nativeMarkedOpenIso_of_pairedDVRParameterSides
    {P A Q B C I J K L M N : Type}
    [CommRing P] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Field Q]
    [CommRing B] [CommRing C] [Algebra P B] [Algebra P C]
    [Algebra P A] [Algebra A Q] [Algebra P Q] [IsScalarTower P A Q]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y U V : Scheme} (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of A))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (s : Spec (.of Q) ⟶ Spec (.of A)) (hScalar : s = Spec.algebraMap A Q)
    (m : M → (Spec (.of A) ⟶ X)) (n : N → (Spec (.of A) ⟶ Y))
    (hm : ∀ t, m t ≫ c = 𝟙 _) (hn : ∀ t, n t ≫ d = 𝟙 _)
    (hiM : ∀ z : Spec (.of A), Function.Injective (fun t => m t z))
    (hiN : ∀ z : Spec (.of A), Function.Injective (fun t => n t z))
    (hM : (Set.range i)ᶜ = ⋃ t, Set.range (m t))
    (hN : (Set.range j)ᶜ = ⋃ t, Set.range (n t))
    (τ : M ≃ N) (pole : M) (degree : ℕ) (hDegree : degree ≠ 0)
    (W : pullback s c ≅ pullback s d) (H : pullback s (i ≫ c) ≅ pullback s (j ≫ d))
    (hW : W.hom ≫ pullback.fst s d = pullback.fst s c)
    (hH : H.hom ≫ coefficientModelMap s d j = coefficientModelMap s c i ≫ W.hom)
    (hMatch : ∀ t, chosenPlaceResidueSection s c (m t) (hm t) ≫ W.hom =
      chosenPlaceResidueSection s d (n (τ t)) (hn (τ t)))
    (a : I → B) (b : J → C) (ra : Finset (MvPolynomial I P)) (rb : Finset (MvPolynomial J P))
    (p : {t : M // t ≠ pole} → B →ₐ[P] P) (q : {t : N // t ≠ τ pole} → C →ₐ[P] P)
    (bCoeff : MarkedIsomEquationCoefficients (R := P) (C₀ := K)
      (markedIsomFirstAlgebraEquation a rb))
    (cCoeff : MarkedIsomEquationCoefficients (R := P) (C₀ := L)
      (markedIsomSecondAlgebraEquation b ra))
    (left : HasNativeMarkedDVRParameterSide c s hScalar m hm pole degree a ra p bCoeff.elements)
    (right :
      HasNativeMarkedDVRParameterSide d s hScalar n hn (τ pole) degree b rb q cCoeff.elements) :
    let ν := markEquivWithoutPole τ pole
    let D := BoundedMarkedIsomParameterRing a b ra rb p (q ∘ ν) bCoeff cCoeff
    (∀ u : D →+* Q,
      u.comp (algebraMap P D) = (algebraMap A Q).comp (algebraMap P A) →
      ∃ z : D →+* A, z.comp (algebraMap P D) = algebraMap P A ∧
        (algebraMap A Q).comp z = u) →
    ∃ (J : U ≅ V) (_hJ : J.hom ≫ (j ≫ d) = i ≫ c),
      H.hom ≫ pullback.snd s (j ≫ d) = pullback.snd s (i ≫ c) ≫ J.hom := by
  intro ν D hLift
  have hRange : (Set.range j)ᶜ = ⋃ t, Set.range (n (τ t)) :=
    hN.trans (τ.surjective.iUnion_comp (fun t => Set.range (n t))).symm
  obtain ⟨hR, hA, hQ, _, hI, basis, l, hSurj, hKer, hEval, hEvalQ, hLI, hLIQ, hSpan⟩ := left
  obtain ⟨hR', hA', hQ', _, hI', basis', l', hSurj', hKer', hEval', hEvalQ',
    hLI', hLIQ', hSpan'⟩ := right
  let O := ((m pole).ker ^ degree).supportComplement
  let V₀ := ((n (τ pole)).ker ^ degree).supportComplement
  let Oₛ := ((chosenPlaceResidueSection s c (m pole) (hm pole)).ker ^ degree).supportComplement
  let Vₛ :=
    ((chosenPlaceResidueSection s d (n (τ pole)) (hn (τ pole))).ker ^ degree).supportComplement
  let f := affineChartPullbackAlgHom c (pullback.fst s c) (pullback.snd s c)
    (nativeResidueProjection_base c s hScalar) O Oₛ hR
  let g := affineChartPullbackAlgHom d (pullback.fst s d) (pullback.snd s d)
    (nativeResidueProjection_base d s hScalar) V₀ Vₛ hR'
  exact exists_nativeMarkedOpenIso_projection_of_parameterPointLift_of_spans
    a b ra rb c d i j s W H hW hH m (n ∘ τ) hm (fun t => hn (τ t)) hiM
    (fun z => (hiN z).comp τ.injective) hM hRange hMatch pole degree hDegree p (q ∘ ν)
    bCoeff cCoeff hI hI' basis basis' hQ (fun t => hQ' (ν t)) hR hR' l l' f g
    (fun _ => rfl) (fun _ => rfl) hSpan hSpan' hSurj hSurj' hKer hKer' hA
    (fun t => hA' (ν t)) hEval (fun t => hEval' (ν t)) hLI hLI' hEvalQ
    (fun t => hEvalQ' (ν t)) hLIQ hLIQ' hLift

end AnabelianGeometry.WeightFiltration
