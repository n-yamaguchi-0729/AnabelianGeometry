module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedPrimaryFaithfulness

/-!
# The abelianized kernel comparison used by split rigidity

Agreement on the abelianization of the literal arithmetic kernels implies
agreement on the primary geometric maps of the split models. This gives the
geometric inner comparison used to descend the original marked map.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

private theorem metabelianPrimaryEquiv_eq_of_abelianizedKernel_eq
    {A B Γ G H : Type*}
    [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [Group Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (q : A →* Γ) (r : B →* Γ) [hKr : IsTopologicalGroup r.ker]
    (E : MaxSolvQuot G 2 ≃ₜ* q.ker)
    (F : MaxSolvQuot H 2 ≃ₜ* r.ker) (e f : OverQuotientEquiv q r) :
    let eK := kernelContinuousMulEquiv e.val q r e.property
    let fK := kernelContinuousMulEquiv f.val q r f.property
    (∀ x, TopologicalAbelianization.mk r.ker (eK x) =
      TopologicalAbelianization.mk r.ker (fK x)) →
    metabelianInducedAbelianEquiv ((E.trans eK).trans F.symm) =
      metabelianInducedAbelianEquiv ((E.trans fK).trans F.symm) := by
  intro eK fK h
  apply ContinuousMulEquiv.ext
  intro a
  obtain ⟨x, rfl⟩ := metabelianAbelianProjection_surjective G a
  rw [metabelianInducedAbelianEquiv_projection, metabelianInducedAbelianEquiv_projection]
  apply (metabelianAbelianizationEquiv H).injective
  rw [metabelianAbelianizationEquiv_projection, metabelianAbelianizationEquiv_projection]
  exact (TopologicalAbelianization.congr_apply_mk F.symm (eK (E x))).symm.trans
    ((congrArg (TopologicalAbelianization.congr F.symm) (h (E x))).trans
      (TopologicalAbelianization.congr_apply_mk F.symm (fK (E x))))

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Agreement after abelianizing the two literal arithmetic kernels suffices
for geometric inner equivalence of the marked maps of split configurations. -/
theorem bare_rationalConfiguration_geometricInnerRelated_of_equal_kernelAbelianization
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] :
    let q := (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    let r := (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom
    ∀ e f : OverQuotientEquiv q r,
      let eK := kernelContinuousMulEquiv e.val q r e.property
      let fK := kernelContinuousMulEquiv f.val q r f.property
      (∀ x, TopologicalAbelianization.mk r.ker (eK x) =
        TopologicalAbelianization.mk r.ker (fK x)) → GeometricInnerRelated e f := by
  intro q r e f eK fK h
  let E := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen s : Scheme)
    ((rationalConfigurationOpen s).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω₁) ell
  let F := geometricProPMetabelianKernelEquiv k κ (rationalConfigurationOpen t : Scheme)
    ((rationalConfigurationOpen t).ι ≫ π k 1)
    ((originalFieldGeometricScheme k κ t).genericExtensionMorphism Ω₂) ell
  let hKr : IsTopologicalGroup r.ker :=
    Topology.IsInducing.isTopologicalGroup F.symm F.symm.toHomeomorph.isInducing
  have hprimary := metabelianPrimaryEquiv_eq_of_abelianizedKernel_eq q r E F e f h
    (hKr := hKr)
  exact bare_rationalConfiguration_geometricInnerRelated_of_equal_primary
    k κ s t ht Ω₁ Ω₂ ell e f hprimary

end AnabelianGeometry.WeightFiltration
