/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterActualChartRigidity

/-! # Finite étale parameters on the actual geometric charts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A coefficient family on the generator chart is obtained from a complete
normalized basis of a higher power of the same marked pole. -/
def IsNormalizedMarkedCoefficientFamily
    {k J : Type} [Field k] {X : Scheme} (c : X ⟶ Spec (.of k))
    (s : Spec (.of k) ⟶ X) (U : X.Opens) (a : J → Γ(X, U)) : Prop :=
  ∃ (m : ℕ) (_hm : m ≠ 0) (H : X.IdealSheafData) (_hH : H = s.ker ^ m)
    (hi : H.IsInvertible) (_hNonempty : Nonempty H.supportComplement),
    let _ : Module k Γ(H.invModule, ⊤) := moduleSectionsOfHom c H.invModule ⊤
    let _ : Algebra k Γ(X, H.supportComplement) := algebraOfHom c H.supportComplement
    let _ : Algebra k Γ(X, U) := algebraOfHom c U
    ∃ (b : Module.Basis J k Γ(H.invModule, ⊤))
      (e : Γ(X, H.supportComplement) ≃ₐ[k] Γ(X, U)),
      a = fun j => e (markedPoleSectionFunction H hi (b j))

/-- Independence follows from normalization on the actual fibre. -/
theorem IsNormalizedMarkedCoefficientFamily.linearIndependent
    {k J : Type} [Field k] {X : Scheme} [IsIntegral X] (c : X ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (s : Spec (.of k) ⟶ X) (hs : s ≫ c = 𝟙 _) (U : X.Opens) (a : J → Γ(X, U))
    (h : IsNormalizedMarkedCoefficientFamily c s U a) :
    let _ : Algebra k Γ(X, U) := algebraOfHom c U
    LinearIndependent k a := by
  intro algU
  obtain ⟨m, hm, H, hH, hI, hNonempty, b, e, rfl⟩ := h
  let : Nonempty H.supportComplement := hNonempty
  exact normalizedPoleCoefficients_linearIndependent_of_chartEquiv c s hs m hm H hH hI U b e

/-- Finite étaleness of the exact parameter algebra, with the rigidity and
independence premises supplied by the two actual geometric pole charts. -/
theorem boundedMarkedParameterTensor_finiteEtale_of_normalizedCharts
    {R K L A B I J M N C₀ D₀ : Type} [CommRing R] [Field K] [Field L]
    [IsAlgClosed L] [CharZero L] [CommRing A] [CommRing B]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra R A] [Algebra R B]
    [Fintype I] [Fintype J] [Fintype M] [Fintype N] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (c : X ⟶ Spec (.of L)) (d : Y ⟶ Spec (.of L)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    (s : M → (Spec (.of L) ⟶ X)) (t : N → (Spec (.of L) ⟶ Y))
    (hs : ∀ i, s i ≫ c = 𝟙 _) (ht : ∀ i, t i ≫ d = 𝟙 _)
    (hDistinctS : Function.Injective (fun i => s i (IsLocalRing.closedPoint L)))
    (hDistinctT : Function.Injective (fun i => t i (IsLocalRing.closedPoint L)))
    (m : M) (m' : N) (hCardM : 3 ≤ Fintype.card M) (hCardN : 3 ≤ Fintype.card N)
    (n : ℕ) (hn : 0 < n)
    (IX : X.IdealSheafData) (IY : Y.IdealSheafData)
    (hIX : IX = (s m).ker ^ n) (hIY : IY = (t m').ker ^ n)
    (hInvX : IX.IsInvertible) (hInvY : IY.IsInvertible)
    [Nonempty IX.supportComplement] [Nonempty IY.supportComplement]
    (hAffX : IsAffineOpen IX.supportComplement) (hAffY : IsAffineOpen IY.supportComplement)
    (hInsideX : ∀ i : {i // i ≠ m}, ⊤ ≤ (s i.val) ⁻¹ᵁ IX.supportComplement)
    (hInsideY : ∀ i : {i // i ≠ m'}, ⊤ ≤ (t i.val) ⁻¹ᵁ IY.supportComplement)
    (p : {i // i ≠ m} → A →ₐ[R] R) (q : {i // i ≠ m'} → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra))
    (ν : {i // i ≠ m} ≃ {i // i ≠ m'}) :
    let U := IX.supportComplement
    let V := IY.supportComplement
    let _ : Algebra L X.functionField := (baseToFunctionField c).toAlgebra
    let _ : Algebra L Y.functionField := (baseToFunctionField d).toAlgebra
    let _ : Module L Γ(IX.invModule, ⊤) := moduleSectionsOfHom c IX.invModule ⊤
    let _ : Module L Γ(IY.invModule, ⊤) := moduleSectionsOfHom d IY.invModule ⊤
    let _ : Algebra L Γ(X, U) := algebraOfHom c U
    let _ : Algebra L Γ(Y, V) := algebraOfHom d V
    let _ : Algebra R Γ(X, U) := ((algebraMap L Γ(X, U)).comp (algebraMap R L)).toAlgebra
    let _ : Algebra R Γ(Y, V) := ((algebraMap L Γ(Y, V)).comp (algebraMap R L)).toAlgebra
    let p' (i : {i : M // i ≠ m}) : Γ(X, U) →ₐ[L] L :=
      @affineMarkedSectionEvaluation L _ X c (s i.val) (hs i.val) IX.supportComplement (hInsideX i)
    let q' (i : {i : N // i ≠ m'}) : Γ(Y, V) →ₐ[L] L :=
      @affineMarkedSectionEvaluation L _ Y d (t i.val) (ht i.val) IY.supportComplement (hInsideY i)
    ∀ (basisX : Module.Basis I L Γ(IX.invModule, ⊤)) (basisY : Module.Basis J L Γ(IY.invModule, ⊤)),
      2 * genusFF L X.functionField ≤ n → 2 * genusFF L Y.functionField ≤ n →
      ∀ (gA : A →ₐ[R] Γ(X, U)) (gB : B →ₐ[R] Γ(Y, V)),
        gA ∘ a = (fun i => markedPoleSectionFunction IX hInvX (basisX i)) →
        gB ∘ b = (fun j => markedPoleSectionFunction IY hInvY (basisY j)) →
        IsNormalizedMarkedCoefficientFamily c (s m) U (gA ∘ coeffA.elements) →
        IsNormalizedMarkedCoefficientFamily d (t m') V (gB ∘ coeffB.elements) →
        Function.Surjective (aeval (gA ∘ a) : MvPolynomial I L →ₐ[L] Γ(X, U)) →
        Function.Surjective (aeval (gB ∘ b) : MvPolynomial J L →ₐ[L] Γ(Y, V)) →
        RingHom.ker (aeval (gA ∘ a) : MvPolynomial I L →ₐ[L] Γ(X, U)).toRingHom =
          Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑ra : Set (MvPolynomial I R))) →
        RingHom.ker (aeval (gB ∘ b) : MvPolynomial J L →ₐ[L] Γ(Y, V)).toRingHom =
          Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑rb : Set (MvPolynomial J R))) →
        (∀ i z, p' i (gA z) = algebraMap R L (p i z)) →
        (∀ i z, q' i (gB z) = algebraMap R L (q i z)) →
        let D := BoundedMarkedIsomParameterRing a b ra rb p (q ∘ ν) coeffA coeffB
        Module.Finite K (K ⊗[R] D) ∧ Algebra.Etale K (K ⊗[R] D) := by
  intro U V ffX ffY modX modY algX algY algRX algRY p' q' basisX basisY hLargeX hLargeY
    gA gB hGenX hGenY hCoeffsX hCoeffsY ha hb hka hkb hp hq
  let : IsScalarTower R L Γ(X, U) := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R L Γ(Y, V) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hliX, hDerX⟩ := actualNormalizedMarkedChart_rigidity c s hs hDistinctS m hCardM n hn
    IX hIX hInvX hAffX hInsideX hLargeX basisX
  obtain ⟨hliY, hDerY⟩ := actualNormalizedMarkedChart_rigidity d t ht hDistinctT m' hCardN n hn
    IY hIY hInvY hAffY hInsideY hLargeY basisY
  have hliA : LinearIndependent L (gA ∘ a) := hGenX.symm ▸ hliX
  have hliB : LinearIndependent L (gB ∘ b) := hGenY.symm ▸ hliY
  have hDerA (δ : Derivation L Γ(X, U) Γ(X, U))
      (h : ∀ i, δ (gA (a i)) ∈ Submodule.span L (Set.range (gA ∘ a)))
      (hz : ∀ i z, p' i (δ z) = 0) : δ = 0 := by
    apply hDerX δ _ hz
    intro i
    have hi : δ ((gA ∘ a) i) ∈ Submodule.span L (Set.range (gA ∘ a)) := h i
    rwa [hGenX] at hi
  have hDerB (δ : Derivation L Γ(Y, V) Γ(Y, V))
      (h : ∀ j, δ (gB (b j)) ∈ Submodule.span L (Set.range (gB ∘ b)))
      (hz : ∀ i z, q' i (δ z) = 0) : δ = 0 := by
    apply hDerY δ _ hz
    intro j
    have hj : δ ((gB ∘ b) j) ∈ Submodule.span L (Set.range (gB ∘ b)) := h j
    rwa [hGenY] at hj
  exact boundedMarkedParameterTensor_finiteEtale_forMarkEquiv (K := K)
    a b ra rb p q coeffA coeffB gA gB ha hb hka hkb p' q' hp hq hliA hliB
    (IsNormalizedMarkedCoefficientFamily.linearIndependent c (s m) (hs m) U _ hCoeffsX)
    (IsNormalizedMarkedCoefficientFamily.linearIndependent d (t m') (ht m') V _ hCoeffsY)
    hDerA hDerB ν

end AnabelianGeometry.WeightFiltration
