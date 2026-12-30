/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartTransport

/-! # The normalized pole span on isomorphic scalar models -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurves.RelativeDivisors
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AnabelianGeometry.WeightFiltration

/-- A curve isomorphism preserving the designated pole identifies the complete
normalized spaces even when the two chosen section bases have different
index types. -/
theorem exists_markedPoleSpan_transport
    {K I J : Type} [Field K] {X Y : Scheme}
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K)) [IsSeparated c] [IsSeparated d]
    (E : Y ≅ X) (hE : E.hom ≫ c = d)
    (s : Spec (.of K) ⟶ X) (t : Spec (.of K) ⟶ Y)
    (hs : s ≫ c = 𝟙 _) (ht : t ≫ d = 𝟙 _) (hMark : t ≫ E.hom = s) (n : ℕ) :
    let P := s.ker ^ n
    let Q := t.ker ^ n
    let U := P.supportComplement
    let V := Q.supportComplement
    let _ : Algebra K Γ(X, U) := algebraOfHom c U
    let _ : Algebra K Γ(Y, V) := algebraOfHom d V
    let _ : Module K Γ(P.invModule, ⊤) := moduleSectionsOfHom c P.invModule ⊤
    let _ : Module K Γ(Q.invModule, ⊤) := moduleSectionsOfHom d Q.invModule ⊤
    ∀ (hP : P.IsInvertible) (hQ : Q.IsInvertible)
      (b : Module.Basis I K Γ(P.invModule, ⊤)) (b' : Module.Basis J K Γ(Q.invModule, ⊤)),
    let a i := markedPoleSectionFunction P hP (b i)
    let a' j := markedPoleSectionFunction Q hQ (b' j)
    ∃ (hOpen : E.hom ⁻¹ᵁ U = V) (e : Γ(X, U) ≃ₐ[K] Γ(Y, V)),
      (∀ z, e z = E.hom.appLE U V hOpen.ge z) ∧
      Submodule.span K (Set.range (e ∘ a)) = Submodule.span K (Set.range a') := by
  intro P Q U V algU algV modP modQ hP hQ b b' a a'
  obtain ⟨hOpen, e, he, _, hForward, hInverse⟩ := exists_markedPoleChartAlgEquiv_of_iso
    c d E hE (fun _ : Unit => s) (fun _ => t) (fun _ => hs) (fun _ => ht)
    (fun _ => hMark) () n hP hQ b b'
    (fun m => (m.property (Subsingleton.elim _ _)).elim)
    (fun m => (m.property (Subsingleton.elim _ _)).elim)
  refine ⟨hOpen, e, he, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hForward i
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hMap : (Submodule.span K (Set.range a)).map e.toLinearMap =
        Submodule.span K (Set.range (e ∘ a)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hMap]
    exact ⟨e.symm (a' j), hInverse j, e.apply_symm_apply _⟩

end AnabelianGeometry.WeightFiltration
