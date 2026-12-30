/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ChosenPlaceNativePoleOpen
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterLiftAtChosenResidue
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeMarkedParameterProjection

/-! # The marked parameter realizes the native open lift at the chosen place -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover
open AlgebraicCurves.RelativeDivisors CategoryTheory CategoryTheory.Limits MvPolynomial
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

private theorem markedEvaluation_congr
    {A : Type} [CommRing A] {X : Scheme} (c : X ⟶ Spec (.of A))
    (m n : Spec (.of A) ⟶ X) (h : m = n) (hm : m ≫ c = 𝟙 _) (hn : n ≫ c = 𝟙 _)
    (O : X.Opens) (h₁ : ⊤ ≤ m ⁻¹ᵁ O) (h₂ : ⊤ ≤ n ⁻¹ᵁ O) (z : Γ(X, O)) :
    affineMarkedSectionEvaluation c m hm O h₁ z =
      affineMarkedSectionEvaluation c n hn O h₂ z := by
  subst n
  rfl

/-- At a matching of the actual residue labels, lift the exact chosen
parameter ring and realize it by an isomorphism of the original open
models. The resulting map has the prescribed second pullback projection. -/
theorem exists_nativeMarkedOpenIso_projection_of_parameterPointLift_of_spans
    {R A k B C I J C₀ D₀ M I' J' : Type}
    [CommRing R] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Field k] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]
    [Algebra R B] [Algebra R C] [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → B) (b : J → C) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    {X Y U V : Scheme} (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of A))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : U ⟶ X) (i : V ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion i]
    (s : Spec (.of k) ⟶ Spec (.of A))
    (T : pullback s c ≅ pullback s d) (H : pullback s (j ≫ c) ≅ pullback s (i ≫ d))
    (hT : T.hom ≫ pullback.fst s d = pullback.fst s c)
    (hOpen : H.hom ≫ coefficientModelMap s d i = coefficientModelMap s c j ≫ T.hom)
    (m : M → (Spec (.of A) ⟶ X)) (n : M → (Spec (.of A) ⟶ Y))
    (hm : ∀ t, m t ≫ c = 𝟙 _) (hn : ∀ t, n t ≫ d = 𝟙 _)
    (hiM : ∀ z : Spec (.of A), Function.Injective (fun t => m t z))
    (hiN : ∀ z : Spec (.of A), Function.Injective (fun t => n t z))
    (hM : (Set.range j)ᶜ = ⋃ t, Set.range (m t)) (hN : (Set.range i)ᶜ = ⋃ t, Set.range (n t))
    (hMatch : ∀ t, chosenPlaceResidueSection s c (m t) (hm t) ≫ T.hom =
      chosenPlaceResidueSection s d (n t) (hn t))
    (pole : M) (degree : ℕ) (hDegree : degree ≠ 0)
    (p : {i // i ≠ pole} → B →ₐ[R] R) (q : {i // i ≠ pole} → C →ₐ[R] R)
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffC : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra)) :
    let Xₛ := pullback s c
    let Yₛ := pullback s d
    let cs := pullback.fst s c
    let ds := pullback.fst s d
    let P := pullback.snd s c
    let Q := pullback.snd s d
    let mₛ t := chosenPlaceResidueSection s c (m t) (hm t)
    let nₛ t := chosenPlaceResidueSection s d (n t) (hn t)
    let O := ((m pole).ker ^ degree).supportComplement
    let W := ((n pole).ker ^ degree).supportComplement
    let IB := (mₛ pole).ker ^ degree
    let IC := (nₛ pole).ker ^ degree
    let Oₛ := IB.supportComplement
    let Wₛ := IC.supportComplement
    let _ : Module k Γ(IB.invModule, ⊤) := moduleSectionsOfHom cs IB.invModule ⊤
    let _ : Module k Γ(IC.invModule, ⊤) := moduleSectionsOfHom ds IC.invModule ⊤
    let AB := Γ(X, O)
    let AC := Γ(Y, W)
    let KB := Γ(Xₛ, Oₛ)
    let KC := Γ(Yₛ, Wₛ)
    let _ : Algebra A AB := algebraOfHom c O
    let _ : Algebra A AC := algebraOfHom d W
    let _ : Algebra k KB := algebraOfHom cs Oₛ
    let _ : Algebra k KC := algebraOfHom ds Wₛ
    let _ : Algebra R AB := ((algebraMap A AB).comp (algebraMap R A)).toAlgebra
    let _ : Algebra R AC := ((algebraMap A AC).comp (algebraMap R A)).toAlgebra
    let _ : Algebra A KB := ((algebraMap k KB).comp (algebraMap A k)).toAlgebra
    let _ : Algebra A KC := ((algebraMap k KC).comp (algebraMap A k)).toAlgebra
    let _ : Algebra R KB := ((algebraMap k KB).comp (algebraMap R k)).toAlgebra
    let _ : Algebra R KC := ((algebraMap k KC).comp (algebraMap R k)).toAlgebra
    ∀ (hIB : IB.IsInvertible) (hIC : IC.IsInvertible)
      (basisB : Module.Basis I' k Γ(IB.invModule, ⊤))
      (basisC : Module.Basis J' k Γ(IC.invModule, ⊤))
      (hInsideB : ∀ i : {t : M // t ≠ pole}, ⊤ ≤ (mₛ i.val) ⁻¹ᵁ Oₛ)
      (hInsideC : ∀ i : {t : M // t ≠ pole}, ⊤ ≤ (nₛ i.val) ⁻¹ᵁ Wₛ)
      (hP : Oₛ ≤ P ⁻¹ᵁ O) (hQ : Wₛ ≤ Q ⁻¹ᵁ W)
      (gB : B →ₐ[R] AB) (gC : C →ₐ[R] AC) (fB : AB →ₐ[A] KB) (fC : AC →ₐ[A] KC),
      (∀ z, fB z = P.appLE O Oₛ hP z) → (∀ z, fC z = Q.appLE W Wₛ hQ z) →
      Submodule.span k (Set.range (fun i => fB (gB (a i)))) =
        Submodule.span k (Set.range (fun i => markedPoleSectionFunction IB hIB (basisB i))) →
      Submodule.span k (Set.range (fun j => fC (gC (b j)))) =
        Submodule.span k (Set.range (fun j => markedPoleSectionFunction IC hIC (basisC j))) →
      Function.Surjective (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB) →
      Function.Surjective (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC) →
      RingHom.ker (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑ra : Set (MvPolynomial I R))) →
      RingHom.ker (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑rb : Set (MvPolynomial J R))) →
    ∀ (hmO : ∀ t : {i : M // i ≠ pole}, ⊤ ≤ (m t.val) ⁻¹ᵁ O)
      (hnW : ∀ t : {i : M // i ≠ pole}, ⊤ ≤ (n t.val) ⁻¹ᵁ W),
    let pA : {i : M // i ≠ pole} → Γ(X, O) →ₐ[A] A :=
      fun t => @affineMarkedSectionEvaluation A _ X c (m t.val) (hm t.val) O (hmO t)
    let qA : {i : M // i ≠ pole} → Γ(Y, W) →ₐ[A] A :=
      fun t => @affineMarkedSectionEvaluation A _ Y d (n t.val) (hn t.val) W (hnW t)
    (∀ i z, pA i (gB z) = algebraMap R A (p i z)) →
    (∀ i z, qA i (gC z) = algebraMap R A (q i z)) →
    LinearIndependent A (gB ∘ coeffB.elements) → LinearIndependent A (gC ∘ coeffC.elements) →
    let pₛ : {i : M // i ≠ pole} → Γ(Xₛ, Oₛ) →ₐ[k] k :=
      fun t => @affineMarkedSectionEvaluation k _ Xₛ cs (mₛ t.val)
        (chosenPlaceResidueSection_projections s c (m t.val) (hm t.val)).1 Oₛ (hInsideB t)
    let qₛ : {i : M // i ≠ pole} → Γ(Yₛ, Wₛ) →ₐ[k] k :=
      fun t => @affineMarkedSectionEvaluation k _ Yₛ ds (nₛ t.val)
        (chosenPlaceResidueSection_projections s d (n t.val) (hn t.val)).1 Wₛ (hInsideC t)
    (∀ i z, pₛ i (fB (gB z)) = algebraMap R k (p i z)) →
    (∀ i z, qₛ i (fC (gC z)) = algebraMap R k (q i z)) →
    LinearIndependent k (fB ∘ gB ∘ coeffB.elements) →
    LinearIndependent k (fC ∘ gC ∘ coeffC.elements) →
    let D := BoundedMarkedIsomParameterRing a b ra rb p q coeffB coeffC
    (∀ u : D →+* k,
      u.comp (algebraMap R D) = (algebraMap A k).comp (algebraMap R A) →
      ∃ z : D →+* A, z.comp (algebraMap R D) = algebraMap R A ∧
        (algebraMap A k).comp z = u) →
    ∃ (J : U ≅ V) (_hJ : J.hom ≫ (i ≫ d) = j ≫ c),
      H.hom ≫ pullback.snd s (i ≫ d) = pullback.snd s (j ≫ c) ≫ J.hom := by
  intro Xₛ Yₛ cs ds P Q mₛ nₛ O W IB IC Oₛ Wₛ modB modC AB AC KB KC algAB algAC algKB algKC
    rAB rAC aKB aKC rKB rKC hIB hIC basisB basisC hInsideB hInsideC hP hQ
    gB gC fB fC hFB hFC hGB hGC hSurjB hSurjC hKerB hKerC hmO hnW pA qA
    hpA hqA hlib hlic pₛ qₛ hpₛ hqₛ hlibₛ hlicₛ D hLift
  let : IsSeparated cs := MorphismProperty.of_isPullback (P := @IsSeparated)
    (IsPullback.of_hasPullback s c).flip inferInstance
  let : IsSeparated ds := MorphismProperty.of_isPullback (P := @IsSeparated)
    (IsPullback.of_hasPullback s d).flip inferInstance
  let hmₛ t := (chosenPlaceResidueSection_projections s c (m t) (hm t)).1
  let hnₛ t := (chosenPlaceResidueSection_projections s d (n t) (hn t)).1
  obtain ⟨hPre, E, hEval, hRes⟩ := exists_markedSectionEquiv_lifting_chosenResidueIso_of_spans
    a b ra rb c d cs ds O W P Q T hT mₛ nₛ hmₛ hnₛ hMatch pole degree p q coeffB coeffC
    hIB hIC basisB basisC hInsideB hInsideC hP hQ gB gC fB fC hFB hFC hGB hGC
    hSurjB hSurjC hKerB hKerC pA qA hpA hqA hlib hlic hpₛ hqₛ hlibₛ hlicₛ hLift
  obtain ⟨q, m', hq, hqComp, hqPole, hqMark, hqBoundary⟩ :=
    exists_nativeMarkedOpen_factorThroughPoleComplement c j m hm hiM hM pole degree hDegree
  obtain ⟨q', n', hq', hqComp', hqPole', hqMark', hqBoundary'⟩ :=
    exists_nativeMarkedOpen_factorThroughPoleComplement d i n hn hiN hN pole degree hDegree
  let : IsOpenImmersion q := hq
  let : IsOpenImmersion q' := hq'
  let : IsAffine (O : Scheme) := isAffineOpen_markedPoleComplement c (m pole) (hm pole)
    degree hDegree
  let : IsAffine (W : Scheme) := isAffineOpen_markedPoleComplement d (n pole) (hn pole)
    degree hDegree
  have hm' (t : {i : M // i ≠ pole}) : (m' t ≫ O.ι) ≫ c = 𝟙 _ := by rw [hqMark, hm]
  have hn' (t : {i : M // i ≠ pole}) : (n' t ≫ W.ι) ≫ d = 𝟙 _ := by rw [hqMark', hn]
  have hmO' (t : {i : M // i ≠ pole}) : ⊤ ≤ (m' t ≫ O.ι) ⁻¹ᵁ O := by
    rw [hqMark]
    exact hmO t
  have hnW' (t : {i : M // i ≠ pole}) : ⊤ ≤ (n' t ≫ W.ι) ⁻¹ᵁ W := by
    rw [hqMark']
    exact hnW t
  have hEval' (t : {i : M // i ≠ pole}) (z : Γ(Y, W)) :
      affineMarkedSectionEvaluation c (m' t ≫ O.ι) (hm' t) O (hmO' t) (E z) =
        affineMarkedSectionEvaluation d (n' t ≫ W.ι) (hn' t) W (hnW' t) z := by
    exact (markedEvaluation_congr c _ _ (hqMark t) (hm' t) (hm t.val) O
      (hmO' t) (hmO t) (E z)).trans ((hEval t z).trans
        (markedEvaluation_congr d _ _ (hqMark' t) (hn' t) (hn t.val) W
          (hnW' t) (hnW t) z).symm)
  exact exists_nativeMarkedOpenIso_projection_of_markedSectionEquations
    s c d j i O.ι W.ι q q' hqComp hqComp' (m pole) (n pole) (hm pole) (hn pole)
    hqPole hqPole' m' n' hm' hn' hqBoundary hqBoundary' T H hT hOpen (hMatch pole) degree
    hDegree O W O.ι_image_top.symm W.ι_image_top.symm hP hQ hPre hmO' hnW' E hRes hEval'

/-- Present the same pole spans using a specified pair of normalized bases. -/
theorem exists_nativeMarkedOpenIso_projection_of_parameterPointLift
    {R A k B C I J C₀ D₀ M : Type}
    [CommRing R] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Field k] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra A k] [Algebra R k] [IsScalarTower R A k]
    [Algebra R B] [Algebra R C] [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → B) (b : J → C) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    {X Y U V : Scheme} (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of A))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : U ⟶ X) (i : V ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion i]
    (s : Spec (.of k) ⟶ Spec (.of A))
    (T : pullback s c ≅ pullback s d) (H : pullback s (j ≫ c) ≅ pullback s (i ≫ d))
    (hT : T.hom ≫ pullback.fst s d = pullback.fst s c)
    (hOpen : H.hom ≫ coefficientModelMap s d i = coefficientModelMap s c j ≫ T.hom)
    (m : M → (Spec (.of A) ⟶ X)) (n : M → (Spec (.of A) ⟶ Y))
    (hm : ∀ t, m t ≫ c = 𝟙 _) (hn : ∀ t, n t ≫ d = 𝟙 _)
    (hiM : ∀ z : Spec (.of A), Function.Injective (fun t => m t z))
    (hiN : ∀ z : Spec (.of A), Function.Injective (fun t => n t z))
    (hM : (Set.range j)ᶜ = ⋃ t, Set.range (m t)) (hN : (Set.range i)ᶜ = ⋃ t, Set.range (n t))
    (hMatch : ∀ t, chosenPlaceResidueSection s c (m t) (hm t) ≫ T.hom =
      chosenPlaceResidueSection s d (n t) (hn t))
    (pole : M) (degree : ℕ) (hDegree : degree ≠ 0)
    (p : {i // i ≠ pole} → B →ₐ[R] R) (q : {i // i ≠ pole} → C →ₐ[R] R)
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffC : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra)) :
    let Xₛ := pullback s c
    let Yₛ := pullback s d
    let cs := pullback.fst s c
    let ds := pullback.fst s d
    let P := pullback.snd s c
    let Q := pullback.snd s d
    let mₛ t := chosenPlaceResidueSection s c (m t) (hm t)
    let nₛ t := chosenPlaceResidueSection s d (n t) (hn t)
    let O := ((m pole).ker ^ degree).supportComplement
    let W := ((n pole).ker ^ degree).supportComplement
    let IB := (mₛ pole).ker ^ degree
    let IC := (nₛ pole).ker ^ degree
    let Oₛ := IB.supportComplement
    let Wₛ := IC.supportComplement
    let _ : Module k Γ(IB.invModule, ⊤) := moduleSectionsOfHom cs IB.invModule ⊤
    let _ : Module k Γ(IC.invModule, ⊤) := moduleSectionsOfHom ds IC.invModule ⊤
    let AB := Γ(X, O)
    let AC := Γ(Y, W)
    let KB := Γ(Xₛ, Oₛ)
    let KC := Γ(Yₛ, Wₛ)
    let _ : Algebra A AB := algebraOfHom c O
    let _ : Algebra A AC := algebraOfHom d W
    let _ : Algebra k KB := algebraOfHom cs Oₛ
    let _ : Algebra k KC := algebraOfHom ds Wₛ
    let _ : Algebra R AB := ((algebraMap A AB).comp (algebraMap R A)).toAlgebra
    let _ : Algebra R AC := ((algebraMap A AC).comp (algebraMap R A)).toAlgebra
    let _ : Algebra A KB := ((algebraMap k KB).comp (algebraMap A k)).toAlgebra
    let _ : Algebra A KC := ((algebraMap k KC).comp (algebraMap A k)).toAlgebra
    let _ : Algebra R KB := ((algebraMap k KB).comp (algebraMap R k)).toAlgebra
    let _ : Algebra R KC := ((algebraMap k KC).comp (algebraMap R k)).toAlgebra
    ∀ (hIB : IB.IsInvertible) (hIC : IC.IsInvertible)
      (basisB : Module.Basis I k Γ(IB.invModule, ⊤))
      (basisC : Module.Basis J k Γ(IC.invModule, ⊤))
      (hInsideB : ∀ i : {t : M // t ≠ pole}, ⊤ ≤ (mₛ i.val) ⁻¹ᵁ Oₛ)
      (hInsideC : ∀ i : {t : M // t ≠ pole}, ⊤ ≤ (nₛ i.val) ⁻¹ᵁ Wₛ)
      (hP : Oₛ ≤ P ⁻¹ᵁ O) (hQ : Wₛ ≤ Q ⁻¹ᵁ W)
      (gB : B →ₐ[R] AB) (gC : C →ₐ[R] AC) (fB : AB →ₐ[A] KB) (fC : AC →ₐ[A] KC),
      (∀ z, fB z = P.appLE O Oₛ hP z) → (∀ z, fC z = Q.appLE W Wₛ hQ z) →
      (∀ i, fB (gB (a i)) = markedPoleSectionFunction IB hIB (basisB i)) →
      (∀ j, fC (gC (b j)) = markedPoleSectionFunction IC hIC (basisC j)) →
      Function.Surjective (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB) →
      Function.Surjective (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC) →
      RingHom.ker (aeval (gB ∘ a) : MvPolynomial I A →ₐ[A] AB).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑ra : Set (MvPolynomial I R))) →
      RingHom.ker (aeval (gC ∘ b) : MvPolynomial J A →ₐ[A] AC).toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑rb : Set (MvPolynomial J R))) →
    ∀ (hmO : ∀ t : {i : M // i ≠ pole}, ⊤ ≤ (m t.val) ⁻¹ᵁ O)
      (hnW : ∀ t : {i : M // i ≠ pole}, ⊤ ≤ (n t.val) ⁻¹ᵁ W),
    let pA : {i : M // i ≠ pole} → Γ(X, O) →ₐ[A] A :=
      fun t => @affineMarkedSectionEvaluation A _ X c (m t.val) (hm t.val) O (hmO t)
    let qA : {i : M // i ≠ pole} → Γ(Y, W) →ₐ[A] A :=
      fun t => @affineMarkedSectionEvaluation A _ Y d (n t.val) (hn t.val) W (hnW t)
    (∀ i z, pA i (gB z) = algebraMap R A (p i z)) →
    (∀ i z, qA i (gC z) = algebraMap R A (q i z)) →
    LinearIndependent A (gB ∘ coeffB.elements) → LinearIndependent A (gC ∘ coeffC.elements) →
    let pₛ : {i : M // i ≠ pole} → Γ(Xₛ, Oₛ) →ₐ[k] k :=
      fun t => @affineMarkedSectionEvaluation k _ Xₛ cs (mₛ t.val)
        (chosenPlaceResidueSection_projections s c (m t.val) (hm t.val)).1 Oₛ (hInsideB t)
    let qₛ : {i : M // i ≠ pole} → Γ(Yₛ, Wₛ) →ₐ[k] k :=
      fun t => @affineMarkedSectionEvaluation k _ Yₛ ds (nₛ t.val)
        (chosenPlaceResidueSection_projections s d (n t.val) (hn t.val)).1 Wₛ (hInsideC t)
    (∀ i z, pₛ i (fB (gB z)) = algebraMap R k (p i z)) →
    (∀ i z, qₛ i (fC (gC z)) = algebraMap R k (q i z)) →
    LinearIndependent k (fB ∘ gB ∘ coeffB.elements) →
    LinearIndependent k (fC ∘ gC ∘ coeffC.elements) →
    let D := BoundedMarkedIsomParameterRing a b ra rb p q coeffB coeffC
    (∀ u : D →+* k,
      u.comp (algebraMap R D) = (algebraMap A k).comp (algebraMap R A) →
      ∃ z : D →+* A, z.comp (algebraMap R D) = algebraMap R A ∧
        (algebraMap A k).comp z = u) →
    ∃ (J : U ≅ V) (_hJ : J.hom ≫ (i ≫ d) = j ≫ c),
      H.hom ≫ pullback.snd s (i ≫ d) = pullback.snd s (j ≫ c) ≫ J.hom := by
  intro Xₛ Yₛ cs ds P Q mₛ nₛ O W IB IC Oₛ Wₛ modB modC AB AC KB KC algAB algAC algKB algKC
    rAB rAC aKB aKC rKB rKC hIB hIC basisB basisC hInsideB hInsideC hP hQ
    gB gC fB fC hFB hFC hGB hGC hSurjB hSurjC hKerB hKerC hmO hnW pA qA
    hpA hqA hlib hlic pₛ qₛ hpₛ hqₛ hlibₛ hlicₛ D hLift
  exact exists_nativeMarkedOpenIso_projection_of_parameterPointLift_of_spans
    a b ra rb c d j i s T H hT hOpen m n hm hn hiM hiN hM hN hMatch pole degree hDegree
    p q coeffB coeffC hIB hIC basisB basisC hInsideB hInsideC hP hQ gB gC fB fC hFB hFC
    (congrArg (fun z => Submodule.span k (Set.range z)) (funext hGB))
    (congrArg (fun z => Submodule.span k (Set.range z)) (funext hGC))
    hSurjB hSurjC hKerB hKerC hmO hnW hpA hqA hlib hlic hpₛ hqₛ hlibₛ hlicₛ hLift

end AnabelianGeometry.WeightFiltration
