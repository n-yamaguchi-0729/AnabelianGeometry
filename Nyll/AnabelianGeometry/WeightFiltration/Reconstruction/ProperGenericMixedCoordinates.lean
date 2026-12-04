/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveConstantMixed

/-! # Mixed coordinates of the actual proper generic coefficient projection -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.GeometricFundamentalGroup
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The proper generic comparison identifies the actual mixed geometric
groups on representatives and intertwines every compatible pointed
action up to inner conjugation. -/
theorem exists_properGenericMixedCoordinates
    (sigma : Set ℕ) (K L : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [IsAlgClosed L] [Algebra K L]
    {U W : Scheme} [IsIntegral U] [CompactSpace U] [ConnectedSpace W]
    (u : U ⟶ Spec (.of K)) [IsProper u] [SmoothOfRelativeDimension 1 u]
    (P : W ⟶ U) (w : W ⟶ Spec (.of L)) (hP : IsPullback w P (Spec.algebraMap K L) u)
    {Ω Λ : Type} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ U) :
    ∃ (r : fiber (x ≫ P) ≅ fiber y)
      (M : Quotient (G := π₁ᵉᵗ(x)) sigma ≃ₜ* Quotient (G := π₁ᵉᵗ(y)) sigma),
      (∀ z : π₁ᵉᵗ(x),
        M (MixedAbelianProSigma.mk sigma z) =
          MixedAbelianProSigma.mk sigma (r.conjAut (fundamentalGroupHom P x z))) ∧
      ∀ (a : W ⟶ W) (b : U ⟶ U), a ≫ P = P ≫ b →
        ∀ (r : fiber (x ≫ a) ≅ fiber x) (t : fiber (y ≫ b) ≅ fiber y),
        let A := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut r)).comp
          (fundamentalGroupHom a x)
        let B := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom b y)
        ∃ z, ∀ v, M (MixedAbelianProSigma.map sigma A v) =
          z * MixedAbelianProSigma.map sigma B (M v) * z⁻¹ := by
  have hCart : IsPullback w P (Spec.algebraMap K L) ((𝟙 U) ≫ u) := by
    rw [Category.id_comp]
    exact hP
  obtain ⟨r⟩ := nonempty_fiber_iso (x ≫ P) y
  obtain ⟨M, _, hRep, _, _, hAction⟩ :=
    exists_mixedAndAbelianEquiv_constantExtension_coefficientActions
      sigma K L u (𝟙 U) P w hCart x y r
  exact ⟨r, M, hRep, fun a b h r t => (hAction a b h.symm r t).2⟩

end AnabelianGeometry.WeightFiltration
