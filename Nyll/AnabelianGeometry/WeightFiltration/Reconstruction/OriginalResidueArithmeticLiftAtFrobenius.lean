/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalNativeArithmeticTransport

/-! # The residue arithmetic lift at the actual original Frobenius path -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- Consume the inner comparison of the two actual Frobenius squares. The
result uses the same residue arithmetic projection and specializes the
chosen original geometric generic point and its chosen Frobenius path. -/
theorem exists_originalResidueArithmeticLift_at_Frobenius
    {U V : Scheme} [ConnectedSpace U] [ConnectedSpace V]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (F : U ≅ U) (B : V ≅ V) (t : fiber (x ≫ F.hom) ≅ fiber x)
    (s : fiber (y ≫ B.hom) ≅ fiber y)
    {G H P : Type 1} {Γ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) [CompactSpace π.ker]
    (q : H →ₜ* G) (g : H →ₜ* P)
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (M : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma ≃ₜ*
      MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(y)) sigma) (γ : Γ) :
    let d := FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t)
    let D := FullOuterEquiv.schemeIsoGroupEquiv y y B (pullbackFiberIso B.hom y ≪≫ s)
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom F.hom x)
    let β := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut s)).comp
      (fundamentalGroupHom B.hom y)
    (∃ z, ∀ v, M (MixedAbelianProSigma.map sigma α v) =
      z * MixedAbelianProSigma.map sigma β (M v) * z⁻¹) →
    ∀ (native : ClosedMixedFibreArithmeticLift sigma π q g sp d γ),
      let J := (MixedAbelianProSigma.congr sigma native.geometricEquiv).trans
        (arithmeticGeometricKernelEquiv sigma π)
      let S := sp.comp (ContinuousMonoidHom.toContinuousMonoidHom M.symm)
      ∃ b : ArithmeticQuotient sigma π.ker, arithmeticProjection sigma π b = γ ∧
        ∀ v, J (S (MixedAbelianProSigma.congr sigma D v)) = MulAut.conjNormal b (J (S v)) := by
  intro d D α β hInner native J S
  obtain ⟨z, hz⟩ := hInner
  have h (v : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma) :
      M (MixedAbelianProSigma.congr sigma d v) =
        z * MixedAbelianProSigma.congr sigma D (M v) * z⁻¹ := by
    rw [mixedCongr_schemeIsoGroupEquiv_apply sigma x F t,
      mixedCongr_schemeIsoGroupEquiv_apply sigma y B s]
    exact hz v
  exact ClosedMixedFibreArithmeticLift.exists_originalLift sigma π q g sp d D γ native M z h

end AnabelianGeometry.WeightFiltration
