/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.HigherFromNormalizedLow

/-! # Higher coefficient bounds in the actual direct scalar chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AnabelianGeometry.WeightFiltration

/-- The higher bound is transported to the direct chart along the same
comparison that carries the geometric functions. The actual pullback of a
coefficient through the higher chart agrees with the two low scalar maps. -/
theorem directHigherCoefficientSpan
    {K E V I : Type} [Field K] {S R H Q : Scheme}
    (US : S.Opens) (UR : R.Opens) (UH : H.Opens) (UQ : Q.Opens)
    [Algebra K Γ(H, UH)] [Algebra K Γ(Q, UQ)]
    (a : Q ⟶ H) (b : H ⟶ S) (φ : Q ⟶ R) (g : R ⟶ S) (hSquare : a ≫ b = φ ≫ g)
    (ha : UQ ≤ a ⁻¹ᵁ UH) (hb : UH ≤ b ⁻¹ᵁ US)
    (hφ : UQ ≤ φ ⁻¹ᵁ UR) (hg : UR ≤ g ⁻¹ᵁ US)
    (e : Γ(H, UH) ≃ₐ[K] Γ(Q, UQ)) (he : ∀ v, e v = a.appLE UH UQ ha v)
    (u : I → Γ(H, UH)) (v : I → Γ(R, UR))
    (hBasis : ∀ i, e (u i) = φ.appLE UR UQ hφ (v i))
    (equations : E → MvPolynomial V Γ(S, US))
    (hSpan : ∀ i d,
      b.appLE US UH hb ((equations i).coeff d) ∈ Submodule.span K (Set.range u)) :
    ∀ i d, φ.appLE UR UQ hφ (g.appLE US UR hg ((equations i).coeff d)) ∈
      Submodule.span K (Set.range (fun j => φ.appLE UR UQ hφ (v j))) := by
  intro i d
  let hLeft := ha.trans ((TopologicalSpace.Opens.map a.base).map (homOfLE hb)).le
  let hRight := hφ.trans ((TopologicalSpace.Opens.map φ.base).map (homOfLE hg)).le
  have hComp : b.appLE US UH hb ≫ a.appLE UH UQ ha = g.appLE US UR hg ≫ φ.appLE UR UQ hφ :=
    (Scheme.Hom.appLE_comp_appLE a b US UH UQ hb ha).trans
      ((Scheme.Hom.appLE_congr_hom hSquare US UQ hLeft hRight).trans
        (Scheme.Hom.appLE_comp_appLE φ g US UR UQ hg hφ).symm)
  have hImage : e (b.appLE US UH hb ((equations i).coeff d)) ∈
      (Submodule.span K (Set.range u)).map e.toLinearMap :=
    Submodule.mem_map_of_mem (hSpan i d)
  have hFunctions : (fun z => e z) ∘ u = fun j => φ.appLE UR UQ hφ (v j) := funext hBasis
  rw [Submodule.map_span, ← Set.range_comp] at hImage
  change e (b.appLE US UH hb ((equations i).coeff d)) ∈
    Submodule.span K (Set.range ((fun z => e z) ∘ u)) at hImage
  rw [hFunctions, he] at hImage
  exact (congrArg (fun f : Γ(S, US) ⟶ Γ(Q, UQ) => f ((equations i).coeff d)) hComp) ▸ hImage

end AnabelianGeometry.WeightFiltration
