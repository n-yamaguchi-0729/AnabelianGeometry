/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMixedSpecializationTransport

/-! # Transfer of the original residue Frobenius lift along the literal generic comparison -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v

/-- The residue arithmetic lift for the same completed specialization also
intertwines the original generic action. The inner difference between the
original and completed actions changes the lift within the same residue coset. -/
theorem ClosedMixedFibreArithmeticLift.exists_originalLift
    {G H U V P : Type u} {Γ : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) [CompactSpace π.ker]
    (q : H →ₜ* G) (g : H →ₜ* P)
    (sp : MixedAbelianProSigma.Quotient (G := U) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (d : U ≃ₜ* U) (D : V ≃ₜ* V) (γ : Γ)
    (native : ClosedMixedFibreArithmeticLift sigma π q g sp d γ)
    (C : MixedAbelianProSigma.Quotient (G := U) sigma ≃ₜ*
      MixedAbelianProSigma.Quotient (G := V) sigma)
    (z : MixedAbelianProSigma.Quotient (G := V) sigma)
    (hz : ∀ a, C (MixedAbelianProSigma.congr sigma d a) =
      z * MixedAbelianProSigma.congr sigma D (C a) * z⁻¹) :
    let J := (MixedAbelianProSigma.congr sigma native.geometricEquiv).trans
      (arithmeticGeometricKernelEquiv sigma π)
    let S := sp.comp (ContinuousMonoidHom.toContinuousMonoidHom C.symm)
    ∃ b : ArithmeticQuotient sigma π.ker, arithmeticProjection sigma π b = γ ∧
      ∀ a, J (S (MixedAbelianProSigma.congr sigma D a)) =
        MulAut.conjNormal b (J (S a)) := by
  intro J S
  let s := J.toMulEquiv.toMonoidHom.comp sp.toMonoidHom
  let πσ := (arithmeticProjection sigma π).toMonoidHom
  obtain ⟨b, hb, hAct⟩ := exists_residueArithmeticLift_of_source_equiv πσ C.toMulEquiv s
    (MixedAbelianProSigma.congr sigma d).toMulEquiv
    (MixedAbelianProSigma.congr sigma D).toMulEquiv native.lift z native.intertwines hz
  exact ⟨b, hb.trans native.label, hAct⟩

/-- On the actual geometric representatives, the equivalence attached to a
scheme isomorphism acts by the fundamental-group map followed by the named path. -/
theorem mixedCongr_schemeIsoGroupEquiv_apply
    (sigma : Set ℕ) {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (F : X ≅ X) (t : fiber (x ≫ F.hom) ≅ fiber x)
    (z : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma) :
    MixedAbelianProSigma.congr sigma
        (FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t)) z =
      MixedAbelianProSigma.map sigma
        ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
          (fundamentalGroupHom F.hom x)) z := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma (π₁ᵉᵗ(x))) z
  change MixedAbelianProSigma.congr sigma _ (MixedAbelianProSigma.mk sigma a) =
    MixedAbelianProSigma.map sigma _ (MixedAbelianProSigma.mk sigma a)
  rw [MixedAbelianProSigma.congr_apply_mk, MixedAbelianProSigma.map_apply_mk]
  have hD : FullOuterEquiv.schemeIsoGroupEquiv x x F (pullbackFiberIso F.hom x ≪≫ t) a =
      t.conjAut (fundamentalGroupHom F.hom x a) := by
    rw [FullOuterEquiv.schemeIsoGroupEquiv_apply]
    simp only [autHomOfCompIso_apply, Iso.trans_conjAut]
    rfl
  exact congrArg (MixedAbelianProSigma.mk sigma) hD

end AnabelianGeometry.WeightFiltration
