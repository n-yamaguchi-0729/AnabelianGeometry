/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalSpecializationFrobeniusData
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalResidueArithmeticLiftAtFrobenius
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization

/-! # The original Frobenius actions on the generic and residue groups -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- The two Frobenius lifts can be chosen at one path on the specified
original geometric generic fibre. -/
theorem exists_paired_originalFrobeniusLifts
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]
    {X : Scheme} [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [IsIntegral (pullback (Spec.algebraMap k K) f : Scheme)]
    (marking : TameGenericMarking k K f) (σ : Gal(K/k)) (sigma : Set ℕ)
    {W : Scheme} [ConnectedSpace W] {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (w : Spec (.of Λ) ⟶ W) (F : W ≅ W) (r : fiber (w ≫ F.hom) ≅ fiber w)
    {G H P : Type 1} {Γ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.ker] (q : H →ₜ* G) (g : H →ₜ* P)
    (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(w)) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma) (γ : Γ) :
    let V := pullback (Spec.algebraMap k K) f
    let Ω := SeparableClosure X.functionField
    let _ : Algebra V.functionField Ω := marking.fieldAlgebra
    let x := V.genericExtensionMorphism Ω
    let B := coefficientBaseChangeIso k K f σ
    let a := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut r)).comp
      (fundamentalGroupHom F.hom w)
    let Φ := FullOuterEquiv.schemeIsoGroupEquiv w w F (pullbackFiberIso F.hom w ≪≫ r)
    ∀ (M : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(w)) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma)
      (native : ClosedMixedFibreArithmeticLift sigma π q g sp Φ γ),
      let Match (t : fiber (x ≫ B.hom) ≅ fiber x) :=
        let b := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom B.hom x)
        ∃ z, ∀ v, M (MixedAbelianProSigma.map sigma a v) =
          z * MixedAbelianProSigma.map sigma b (M v) * z⁻¹
      (∀ t, Match t) →
      ∃ (t : fiber (x ≫ B.hom) ≅ fiber x) (h : Match t),
        type_of% (exists_originalGenericArithmeticLift_of_marking k K f marking σ sigma t) ∧
        type_of% (exists_originalResidueArithmeticLift_at_Frobenius
          w x F B r t sigma π q g sp M γ h native) := by
  intro V Ω hΩ x B a Φ M native Match hMatch
  obtain ⟨t⟩ := nonempty_fiber_iso (x ≫ B.hom) x
  have h := hMatch t
  refine ⟨t, h, exists_originalGenericArithmeticLift_of_marking k K f marking σ sigma t, ?_⟩
  exact exists_originalResidueArithmeticLift_at_Frobenius w x F B r t sigma π q g sp M γ h native

end AnabelianGeometry.WeightFiltration
