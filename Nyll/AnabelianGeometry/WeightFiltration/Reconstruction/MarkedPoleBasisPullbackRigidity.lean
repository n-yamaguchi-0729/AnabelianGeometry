/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleAffineChartBasis
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisActualRigidity

/-! # Rigidity of the pulled-back affine functions in the marked parameter equations -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- The images of the original bounded affine functions on a geometric chart
are independent and detect every bounded derivation fixing the actual marks. -/
theorem markedPoleSectionPullback_geometricRigidity
    {K M B : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Fintype M]
    {X Y : Scheme.{u}} [IsIntegral Y]
    (d : Y ⟶ Spec (.of K)) [IsProper d] [SmoothOfRelativeDimension 1 d]
    (σ : M → (Spec (.of K) ⟶ Y)) (hσ : ∀ m, σ m ≫ d = 𝟙 _)
    (hDistinct : Function.Injective (fun m => σ m (IsLocalRing.closedPoint K)))
    (omitted : M) (n : ℕ) (hn : 0 < n)
    (φ : Y ⟶ X) {I : X.IdealSheafData} {J : Y.IdealSheafData}
    (hJpow : J = (σ omitted).ker ^ n) (hI : I.IsInvertible) (hJ : J.IsInvertible)
    [Nonempty J.supportComplement] (hIJ : I.comap φ = J)
    (hAffine : IsAffineOpen J.supportComplement)
    (hInChart : ∀ m : {i // i ≠ omitted}, ⊤ ≤ (σ m.val) ⁻¹ᵁ J.supportComplement)
    (source : B → Γ(I.invModule, ⊤)) :
    let : Algebra K Y.functionField := (baseToFunctionField d).toAlgebra
    let : Module K Γ(J.invModule, ⊤) := moduleSectionsOfHom d J.invModule ⊤
    let V := J.supportComplement
    let : Algebra K Γ(Y, V) := algebraOfHom d V
    2 * genusFF K Y.functionField ≤ n →
    0 < (Fintype.card M : ℤ) + 2 * (genusFF K Y.functionField : ℤ) - 2 →
    ∀ (b : Module.Basis B K Γ(J.invModule, ⊤)),
      let a := fun i => φ.appLE I.supportComplement V (markedPoleComplement_baseChange_le φ hIJ)
        (markedPoleSectionFunction I hI (source i))
      let p := fun m : {i // i ≠ omitted} =>
        affineMarkedSectionEvaluation d (σ m.val) (hσ m.val) V (hInChart m)
      (∀ i, markedPoleSectionFunction J hJ (b i) = a i) →
      LinearIndependent K a ∧
        ∀ δ : Derivation K Γ(Y, V) Γ(Y, V),
          (∀ i, δ (a i) ∈ Submodule.span K (Set.range a)) →
          (∀ m z, p m (δ z) = 0) → δ = 0 := by
  intro fieldAlgebra sectionsModule V chartAlgebra hLarge hStable b a p hb
  obtain ⟨_, _, _, hIndependent, _⟩ :=
    markedPoleSectionBasis_affineChart d (σ omitted) (hσ omitted) n hn.ne' J hJpow hJ b
  have hFamily : (fun i => markedPoleSectionFunction J hJ (b i)) = a := funext hb
  refine ⟨hFamily ▸ hIndependent, ?_⟩
  have hRigidity := derivation_eq_zero_of_actual_markedPoleBasis d σ hσ hDistinct omitted n hn
    J hJpow hJ hAffine hInChart hLarge hStable b
  intro δ hBound hMark
  apply hRigidity δ ?_ hMark
  intro i
  change δ (markedPoleSectionFunction J hJ (b i)) ∈
    Submodule.span K (Set.range (fun j => markedPoleSectionFunction J hJ (b j)))
  rw [hb i, hFamily]
  exact hBound i

end AnabelianGeometry.WeightFiltration
