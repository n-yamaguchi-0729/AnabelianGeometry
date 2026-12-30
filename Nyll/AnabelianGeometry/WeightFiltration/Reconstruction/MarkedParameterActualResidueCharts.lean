/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterActualGenericCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartTransport

/-! # A point of the parameter equations from the actual residue isomorphism -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- The matching of the retained marks after removing the matched poles. -/
def markEquivWithoutPole {M N : Type*} (ν : M ≃ N) (m : M) :
    {j // j ≠ m} ≃ {j // j ≠ ν m} :=
  ν.subtypeEquiv (fun _ => not_congr ν.injective.eq_iff.symm)

/-- A residue compactification isomorphism with its actual matching of
marks yields a point of the exact corresponding parameter algebra. Its
forward and inverse coordinate values are those of the actual chart map. -/
theorem exists_markedParameterPoint_of_residueCurveIso
    {R k A B I J M N C₀ D₀ : Type} [CommRing R] [Field k] [CommRing A] [CommRing B]
    [Algebra R k] [Algebra R A] [Algebra R B]
    [Fintype I] [Fintype J] [Fintype C₀] [Fintype D₀]
    (a : I → A) (b : J → B) (ra : Finset (MvPolynomial I R)) (rb : Finset (MvPolynomial J R))
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (c : X ⟶ Spec (.of k)) (d : Y ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    (s : M → (Spec (.of k) ⟶ X)) (t : N → (Spec (.of k) ⟶ Y))
    (hs : ∀ i, s i ≫ c = 𝟙 _) (ht : ∀ i, t i ≫ d = 𝟙 _)
    (ν : M ≃ N) (m : M) (n : ℕ)
    (E : Y ≅ X) (hE : E.hom ≫ c = d) (hMark : ∀ i, t (ν i) ≫ E.hom = s i)
    (p : {i // i ≠ m} → A →ₐ[R] R) (q : {j // j ≠ ν m} → B →ₐ[R] R)
    (coeffA : MarkedIsomEquationCoefficients (R := R) (C₀ := C₀)
      (markedIsomFirstAlgebraEquation a rb))
    (coeffB : MarkedIsomEquationCoefficients (R := R) (C₀ := D₀)
      (markedIsomSecondAlgebraEquation b ra)) :
    let IX := (s m).ker ^ n
    let IY := (t (ν m)).ker ^ n
    let U := IX.supportComplement
    let V := IY.supportComplement
    let _ : Module k Γ(IX.invModule, ⊤) := moduleSectionsOfHom c IX.invModule ⊤
    let _ : Module k Γ(IY.invModule, ⊤) := moduleSectionsOfHom d IY.invModule ⊤
    let _ : Algebra k Γ(X, U) := algebraOfHom c U
    let _ : Algebra k Γ(Y, V) := algebraOfHom d V
    let _ : Algebra R Γ(X, U) := ((algebraMap k Γ(X, U)).comp (algebraMap R k)).toAlgebra
    let _ : Algebra R Γ(Y, V) := ((algebraMap k Γ(Y, V)).comp (algebraMap R k)).toAlgebra
    let ν₀ := markEquivWithoutPole ν m
    ∀ (hIX : IX.IsInvertible) (hIY : IY.IsInvertible)
      (basisX : Module.Basis I k Γ(IX.invModule, ⊤)) (basisY : Module.Basis J k Γ(IY.invModule, ⊤))
      (hInsideX : ∀ i : {i // i ≠ m}, ⊤ ≤ (s i.val) ⁻¹ᵁ U)
      (hInsideY : ∀ i : {i // i ≠ ν m}, ⊤ ≤ (t i.val) ⁻¹ᵁ V),
      let p' (i : {i : M // i ≠ m}) : Γ(X, U) →ₐ[k] k :=
        @affineMarkedSectionEvaluation k _ X c (s i.val) (hs i.val) U (hInsideX i)
      let q' (i : {i : N // i ≠ ν m}) : Γ(Y, V) →ₐ[k] k :=
        @affineMarkedSectionEvaluation k _ Y d (t i.val) (ht i.val) V (hInsideY i)
      ∀ (gA : A →ₐ[R] Γ(X, U)) (gB : B →ₐ[R] Γ(Y, V)),
        gA ∘ a = (fun i => markedPoleSectionFunction IX hIX (basisX i)) →
        gB ∘ b = (fun j => markedPoleSectionFunction IY hIY (basisY j)) →
        IsNormalizedMarkedCoefficientFamily c (s m) U (gA ∘ coeffA.elements) →
        IsNormalizedMarkedCoefficientFamily d (t (ν m)) V (gB ∘ coeffB.elements) →
        (∀ r ∈ ra, aeval (gA ∘ a) (MvPolynomial.map (algebraMap R k) r) = 0) →
        (∀ r ∈ rb, aeval (gB ∘ b) (MvPolynomial.map (algebraMap R k) r) = 0) →
        (∀ i z, p' i (gA z) = algebraMap R k (p i z)) →
        (∀ i z, q' i (gB z) = algebraMap R k (q i z)) →
        let eqs := markedIsomCoefficientEquation a b ra rb p (q ∘ ν₀) coeffA coeffB
        let D := MvPolynomial (MarkedIsomVariable I J) R ⧸ markedIsomEquationIdeal eqs
        let coordinates := markedIsomQuotientAlgHomEquiv eqs k
        ∃ (hChart : E.hom ⁻¹ᵁ U = V) (e : Γ(X, U) ≃ₐ[k] Γ(Y, V)),
          (∀ z, e z = E.hom.appLE U V hChart.ge z) ∧
          (∀ i, (q' (ν₀ i)).comp e.toAlgHom = p' i) ∧
          (∀ i, e (gA (a i)) ∈ Submodule.span k (Set.range (gB ∘ b))) ∧
          (∀ j, e.symm (gB (b j)) ∈ Submodule.span k (Set.range (gA ∘ a))) ∧
          ∃ v : D →ₐ[R] k,
            (∀ i, e (gA (a i)) = ∑ j, (coordinates v).val (.inl (i, j)) • gB (b j)) ∧
            (∀ j, e.symm (gB (b j)) = ∑ i, (coordinates v).val (.inr (j, i)) • gA (a i)) := by
  intro IX IY U V modX modY algX algY algRX algRY ν₀ hIX hIY basisX basisY hInsideX hInsideY
    p' q' gA gB hGenX hGenY hCoeffsX hCoeffsY hRa hRb hp hq eqs D coordinates
  let : IsScalarTower R k Γ(X, U) := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R k Γ(Y, V) := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hChart, e, he, heMark, heF, heI⟩ := exists_markedPoleChartAlgEquiv_of_iso
    c d E hE s (t ∘ ν) hs (fun i => ht (ν i)) hMark m n hIX hIY basisX basisY
    hInsideX (fun i => hInsideY (ν₀ i))
  let e₀ : Γ(X, U) ≃ₐ[k] Γ(Y, V) := e
  have hF (i : I) : e₀ (gA (a i)) ∈ Submodule.span k (Set.range (gB ∘ b)) := by
    change e₀ ((gA ∘ a) i) ∈ _
    rw [hGenX, hGenY]
    exact heF i
  have hI (j : J) : e₀.symm (gB (b j)) ∈ Submodule.span k (Set.range (gA ∘ a)) := by
    change e₀.symm ((gB ∘ b) j) ∈ _
    rw [hGenX, hGenY]
    exact heI j
  have hliA := IsNormalizedMarkedCoefficientFamily.linearIndependent c (s m) (hs m) U _ hCoeffsX
  have hliB := IsNormalizedMarkedCoefficientFamily.linearIndependent
    d (t (ν m)) (ht (ν m)) V _ hCoeffsY
  refine ⟨hChart, e₀, he, heMark, hF, hI, ?_⟩
  exact exists_markedParameterPoint_of_residueMarkEquiv
    a b ra rb p q coeffA coeffB gA gB hRa hRb p' q' hp hq hliA hliB ν₀ e₀ heMark hF hI

end AnabelianGeometry.WeightFiltration
