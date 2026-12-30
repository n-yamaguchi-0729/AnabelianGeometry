module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedModelPreimageTransport
public import Nyll.AnabelianGeometry.WeightFiltration.SplitMarkedKernelAbelianComparison

/-! # Inner rigidity using a finite split model of the target -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Equality on the literal primary geometric quotient is equality on the
abelianizations of the actual retained arithmetic kernels. -/
theorem markedKernelAbelian_eq_of_equal_induced_primary
    {P Q Γ G H : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (q : P →* Γ) (r : Q →* Γ) [IsTopologicalGroup r.ker]
    (E : MaxSolvQuot G 2 ≃ₜ* q.ker)
    (F : MaxSolvQuot H 2 ≃ₜ* r.ker) (e f : OverQuotientEquiv q r) :
    let eK := kernelContinuousMulEquiv e.val q r e.property
    let fK := kernelContinuousMulEquiv f.val q r f.property
    let Dₑ := (E.trans eK).trans F.symm
    let Df := (E.trans fK).trans F.symm
    metabelianInducedAbelianEquiv Dₑ = metabelianInducedAbelianEquiv Df →
      ∀ x, TopologicalAbelianization.mk r.ker (eK x) =
        TopologicalAbelianization.mk r.ker (fK x) := by
  intro eK fK Dₑ Df h x
  obtain ⟨z, rfl⟩ := E.surjective x
  have hproj : metabelianAbelianProjection H (Dₑ z) =
      metabelianAbelianProjection H (Df z) :=
    (metabelianInducedAbelianEquiv_projection Dₑ z).symm.trans
      ((DFunLike.congr_fun h (metabelianAbelianProjection G z)).trans
        (metabelianInducedAbelianEquiv_projection Df z))
  have hgeom : TopologicalAbelianization.mk (MaxSolvQuot H 2) (Dₑ z) =
      TopologicalAbelianization.mk (MaxSolvQuot H 2) (Df z) :=
    (metabelianAbelianizationEquiv_projection H (Dₑ z)).symm.trans
      ((congrArg (metabelianAbelianizationEquiv H) hproj).trans
        (metabelianAbelianizationEquiv_projection H (Df z)))
  apply (TopologicalAbelianization.congr F.symm).injective
  exact (TopologicalAbelianization.congr_apply_mk F.symm (eK (E z))).trans
    (hgeom.trans (TopologicalAbelianization.congr_apply_mk F.symm (fK (E z))).symm)

/-- Agreement on the original geometric kernel abelianization implies geometric
inner equivalence using only a single split finite model of the target.
The source comparison is pulled back by one of the given marked maps. -/
theorem geometricInnerRelated_of_equal_kernelAbelianization_of_split_target
    (E κ : Type) [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra E κ] [IsAlgClosure E κ]
    (s : Finset (Projectivization E (E × E))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme E κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    {P Q Γ : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group Γ] [TopologicalSpace Γ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (i : Gal(κ/E) →* Γ) (hi : Function.Injective i)
    (hq : Subgroup.center q.toMonoidHom.ker = ⊥) :
    let a := (rationalConfigurationRetainedProjection E κ s Ω ell).toMonoidHom
    ∀ (_T : MarkedModelPreimage q a H i)
      (e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom),
      let eK := kernelContinuousMulEquiv e.val p.toMonoidHom q.toMonoidHom e.property
      let fK := kernelContinuousMulEquiv f.val p.toMonoidHom q.toMonoidHom f.property
      (∀ x, TopologicalAbelianization.mk q.toMonoidHom.ker (eK x) =
        TopologicalAbelianization.mk q.toMonoidHom.ker (fK x)) → GeometricInnerRelated e f := by
  intro a T e f eK fK h
  let J := markedArithmeticPreimageEquiv e.val p.toMonoidHom q.toMonoidHom e.property H
  have hJ (y : H.comap q.toMonoidHom) : p (J.symm y).val = q y.val := by
    have h₁ : p (J.symm y).val = q (e.val (J.symm y).val) := (e.property _).symm
    have h₂ : e.val (J.symm y).val = y.val := congrArg Subtype.val (J.apply_symm_apply y)
    exact h₁.trans (congrArg q h₂)
  let S : MarkedModelPreimage p a H i :=
    ⟨T.equiv.trans J.symm, fun x => (hJ (T.equiv x)).trans (T.label x)⟩
  let eL := e.transportThroughMarkedModels p q H a a i hi S T
  let fL := f.transportThroughMarkedModels p q H a a i hi S T
  have hL := transportThroughMarkedModels_abelianKernel_eq p q H a a i hi S T e f h
  have hInner : GeometricInnerRelated eL fL :=
    bare_rationalConfiguration_geometricInnerRelated_of_equal_kernelAbelianization
      E κ s s hs Ω Ω ell eL fL hL
  exact geometricInnerRelated_of_transportThroughMarkedModels p q H a a i hi S T e f hq hInner

end AnabelianGeometry.WeightFiltration
