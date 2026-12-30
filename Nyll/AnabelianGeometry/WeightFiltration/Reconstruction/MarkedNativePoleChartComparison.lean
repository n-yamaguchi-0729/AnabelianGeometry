/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartNativeScalarIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleSpanIsomorphism

/-! # Normalized sections on the direct and original residue charts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicCurves.RelativeDivisors
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AnabelianGeometry.WeightFiltration

/-- The direct chart and the native chart give the same evaluation maps and
the same normalized pole space in the residue fibre. Their chosen chart
equivalence is the actual map of sections of the specified scheme isomorphism. -/
theorem exists_markedPoleChartAlgEquiv_preservingEvaluations_and_span
    {K M I J : Type} [Field K] {X Y : Scheme}
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K)) [IsSeparated c] [IsSeparated d]
    (E : Y ≅ X) (hE : E.hom ≫ c = d)
    (s : M → (Spec (.of K) ⟶ X)) (t : M → (Spec (.of K) ⟶ Y))
    (hs : ∀ i, s i ≫ c = 𝟙 _) (ht : ∀ i, t i ≫ d = 𝟙 _)
    (hMark : ∀ i, t i ≫ E.hom = s i) (pole : M) (n : ℕ) :
    let P := (s pole).ker ^ n
    let Q := (t pole).ker ^ n
    let U := P.supportComplement
    let V := Q.supportComplement
    let _ : Algebra K Γ(X, U) := algebraOfHom c U
    let _ : Algebra K Γ(Y, V) := algebraOfHom d V
    let _ : Module K Γ(P.invModule, ⊤) := moduleSectionsOfHom c P.invModule ⊤
    let _ : Module K Γ(Q.invModule, ⊤) := moduleSectionsOfHom d Q.invModule ⊤
    ∀ (hP : P.IsInvertible) (hQ : Q.IsInvertible)
      (basis : Module.Basis I K Γ(P.invModule, ⊤))
      (basis' : Module.Basis J K Γ(Q.invModule, ⊤))
      (hU : ∀ i : {j // j ≠ pole}, ⊤ ≤ (s i.val) ⁻¹ᵁ U)
      (hV : ∀ i : {j // j ≠ pole}, ⊤ ≤ (t i.val) ⁻¹ᵁ V),
    let a (i : I) := markedPoleSectionFunction P hP (basis i)
    let b (j : J) := markedPoleSectionFunction Q hQ (basis' j)
    ∃ (hOpen : E.hom ⁻¹ᵁ U = V) (e : Γ(X, U) ≃ₐ[K] Γ(Y, V)),
      (∀ z, e z = E.hom.appLE U V hOpen.ge z) ∧
      (∀ i : {j // j ≠ pole},
        (affineMarkedSectionEvaluation d (t i.val) (ht i.val) V (hV i)).comp e.toAlgHom =
          affineMarkedSectionEvaluation c (s i.val) (hs i.val) U (hU i)) ∧
      Submodule.span K (Set.range (e ∘ a)) = Submodule.span K (Set.range b) := by
  intro P Q U V algU algV modP modQ hP hQ basis basis' hU hV a b
  obtain ⟨hOpen, e, he, hEval⟩ :=
    exists_markedPoleChartAlgEquiv_preservingEvaluations c d E hE s t hs ht hMark pole n hU hV
  obtain ⟨hOpen', e', he', hSpan⟩ :=
    exists_markedPoleSpan_transport c d E hE (s pole) (t pole) (hs pole) (ht pole)
      (hMark pole) n hP hQ basis basis'
  have heq : e' = e := AlgEquiv.ext fun z => (he' z).trans (he z).symm
  exact ⟨hOpen, e, he, hEval, heq ▸ hSpan⟩

end AnabelianGeometry.WeightFiltration
