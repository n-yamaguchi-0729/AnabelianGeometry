/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterPermutation
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisActualRigidity

/-! # Rigidity on the actual normalized marked charts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A higher normalized basis remains independent when its pole complement
is identified with the generator chart. -/
theorem normalizedPoleCoefficients_linearIndependent_of_chartEquiv
    {L B : Type} [Field L] {X : Scheme} [IsIntegral X]
    (c : X ⟶ Spec (.of L)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (s : Spec (.of L) ⟶ X) (hs : s ≫ c = 𝟙 _) (m : ℕ) (hm : m ≠ 0)
    (H : X.IdealSheafData) (hH : H = s.ker ^ m) (hInv : H.IsInvertible)
    [Nonempty H.supportComplement] (U : X.Opens) :
    let _ : Module L Γ(H.invModule, ⊤) := moduleSectionsOfHom c H.invModule ⊤
    let _ : Algebra L Γ(X, H.supportComplement) := algebraOfHom c H.supportComplement
    let _ : Algebra L Γ(X, U) := algebraOfHom c U
    ∀ (b : Module.Basis B L Γ(H.invModule, ⊤)) (e : Γ(X, H.supportComplement) ≃ₐ[L] Γ(X, U)),
      LinearIndependent L (fun j => e (markedPoleSectionFunction H hInv (b j))) := by
  intro sectionsModule oldAlg newAlg b e
  obtain ⟨_, _, _, hLI, _⟩ := markedPoleSectionBasis_affineChart c s hs m hm H hH hInv b
  exact hLI.map' e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

/-- For the actual generic chart the normalized generators are independent,
and bounded derivations fixing the remaining actual sections vanish. -/
theorem actualNormalizedMarkedChart_rigidity_of_hyperbolic
    {L B M : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype M]
    {X : Scheme} [IsIntegral X] (c : X ⟶ Spec (.of L)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] (s : M → (Spec (.of L) ⟶ X))
    (hs : ∀ i, s i ≫ c = 𝟙 _)
    (hDistinct : Function.Injective (fun i => s i (IsLocalRing.closedPoint L)))
    (m : M)
    (hHyper : let _ : Algebra L X.functionField := (baseToFunctionField c).toAlgebra
      2 < 2 * genusFF L X.functionField + Fintype.card M)
    (n : ℕ) (hn : 0 < n)
    (I : X.IdealSheafData) (hIeq : I = (s m).ker ^ n) (hI : I.IsInvertible)
    [Nonempty I.supportComplement] (hAffine : IsAffineOpen I.supportComplement)
    (hInside : ∀ i : {j // j ≠ m}, ⊤ ≤ (s i.val) ⁻¹ᵁ I.supportComplement) :
    let _ : Algebra L X.functionField := (baseToFunctionField c).toAlgebra
    let _ : Module L Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
    let U := I.supportComplement
    let _ : Algebra L Γ(X, U) := algebraOfHom c U
    2 * genusFF L X.functionField ≤ n →
    ∀ b : Module.Basis B L Γ(I.invModule, ⊤),
      let a i := markedPoleSectionFunction I hI (b i)
      let p (i : {j // j ≠ m}) := affineMarkedSectionEvaluation c (s i.val) (hs i.val) U (hInside i)
      LinearIndependent L a ∧
        ∀ δ : Derivation L Γ(X, U) Γ(X, U),
          (∀ i, δ (a i) ∈ Submodule.span L (Set.range a)) →
          (∀ i z, p i (δ z) = 0) → δ = 0 := by
  intro fieldAlgebra sectionModule U chartAlgebra hLarge b a p
  obtain ⟨_, _, _, hLI, _⟩ := markedPoleSectionBasis_affineChart c (s m) (hs m) n hn.ne' I hIeq hI b
  change 2 < 2 * genusFF L X.functionField + Fintype.card M at hHyper
  have hStable : 0 < (Fintype.card M : ℤ) + 2 * (genusFF L X.functionField : ℤ) - 2 := by omega
  exact ⟨hLI, derivation_eq_zero_of_actual_markedPoleBasis c s hs hDistinct
    m n hn I hIeq hI hAffine hInside hLarge hStable b⟩

/-- Three distinct marked points suffice for rigidity in every genus. -/
theorem actualNormalizedMarkedChart_rigidity
    {L B M : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype M]
    {X : Scheme} [IsIntegral X] (c : X ⟶ Spec (.of L)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] (s : M → (Spec (.of L) ⟶ X))
    (hs : ∀ i, s i ≫ c = 𝟙 _)
    (hDistinct : Function.Injective (fun i => s i (IsLocalRing.closedPoint L)))
    (m : M) (hCard : 3 ≤ Fintype.card M) (n : ℕ) (hn : 0 < n)
    (I : X.IdealSheafData) (hIeq : I = (s m).ker ^ n) (hI : I.IsInvertible)
    [Nonempty I.supportComplement] (hAffine : IsAffineOpen I.supportComplement)
    (hInside : ∀ i : {j // j ≠ m}, ⊤ ≤ (s i.val) ⁻¹ᵁ I.supportComplement) :
    let _ : Algebra L X.functionField := (baseToFunctionField c).toAlgebra
    let _ : Module L Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
    let U := I.supportComplement
    let _ : Algebra L Γ(X, U) := algebraOfHom c U
    2 * genusFF L X.functionField ≤ n →
    ∀ b : Module.Basis B L Γ(I.invModule, ⊤),
      let a i := markedPoleSectionFunction I hI (b i)
      let p (i : {j // j ≠ m}) := affineMarkedSectionEvaluation c (s i.val) (hs i.val) U (hInside i)
      LinearIndependent L a ∧
        ∀ δ : Derivation L Γ(X, U) Γ(X, U),
          (∀ i, δ (a i) ∈ Submodule.span L (Set.range a)) →
          (∀ i z, p i (δ z) = 0) → δ = 0 := by
  refine actualNormalizedMarkedChart_rigidity_of_hyperbolic c s hs hDistinct m ?_ n hn
    I hIeq hI hAffine hInside
  intro _
  omega

end AnabelianGeometry.WeightFiltration
