/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayHomRelHPresheafZero
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayCoherentRelHPresheafChow
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayQuasicoherentRelHPresheafChow
public import Mathlib.RingTheory.Noetherian.Basic
import Nyll.SchemeTheory.Cohomology.Sheaves.ChowRestriction
import Nyll.SchemeTheory.Affine.SectionsOnAffineOpens

/-! # The cokernel of the structural section map on a Chow modification -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

section

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {π : Z ⟶ Spec (.of R)}

/-- On an integral scheme, injectivity on the dense locus detects injectivity of a map
whose source is the unit presheaf. -/
private theorem injective_on_dense [IsIntegral Z] {F : OModulePresheaf π} (f : Hom (unit π) F)
    {U : Z.Opens} (dense : Dense (U : Set Z))
    (localInj : ∀ W ≤ U, Function.Injective (f.app W)) (W : Z.Opens) :
    Function.Injective (f.app W) := by
  intro x y h
  rcases (W : Set Z).eq_empty_or_nonempty with empty | inhabited
  · obtain rfl : W = ⊥ := SetLike.ext' empty
    exact @Subsingleton.elim (Γ(Z, (⊥ : Z.Opens)) : Type u) inferInstance x y
  have : Nonempty (W ⊓ U : Z.Opens) :=
    (dense.inter_open_nonempty _ W.isOpen inhabited).to_subtype
  have i : W ⊓ U ≤ W := inf_le_left
  apply map_injective_of_isIntegral Z (homOfLE i)
  exact localInj (W ⊓ U) inf_le_right ((f.naturality_apply i x).trans
    ((congrArg (F.res i) h).trans (f.naturality_apply i y).symm))

/-- The cokernel is supported outside any open where the map is bijective. -/
private theorem cokernel_support {F G : OModulePresheaf π} (f : Hom F G) {U : Z.Opens}
    (localIso : ∀ W ≤ U, Function.Bijective (f.app W)) :
    (coker f).SupportedIn ⟨(U : Set Z)ᶜ, U.isOpen.isClosed_compl⟩ := by
  intro W h
  have inside : W.val ≤ U :=
    Set.disjoint_compl_left_iff_subset.mp (Set.disjoint_iff_inter_eq_empty.mpr h).symm
  exact Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr
    (localIso W.val inside).2)

end

namespace Leray

section

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (p : V ⟶ Z) (π : Z ⟶ Spec (.of R))

private noncomputable def structuralMap : Hom (unit π) (pullOpen p π ⊤) :=
  scalarAction (pullOpen p π ⊤) (fun U => (1 : Γ(V, ⊤ ⊓ p ⁻¹ᵁ U))) fun {_U _U'} h =>
    map_one (V.presheaf.map (homOfLE (inf_le_inf_left ⊤ (p.preimage_mono h))).op).hom

private theorem structuralMap_bijective {U : Z.Opens} [IsIso (p ∣_ U)] :
    Function.Bijective ((structuralMap p π).app U) := by
  have e (W : V.Opens) (h : W = p ⁻¹ᵁ U) : Function.Bijective (p.appLE U W h.le).hom := by
    subst W
    rw [Scheme.Hom.appLE_eq_app]
    have : IsIso (p ∣_ U).appTop := inferInstanceAs (IsIso ((p ∣_ U).app ⊤))
    exact bijective_app_of_bijective_appTop_morphismRestrict p U
      (ConcreteCategory.bijective_of_isIso _)
  have formula : ⇑((structuralMap p π).app U) =
      ⇑(p.appLE U (⊤ ⊓ p ⁻¹ᵁ U) inf_le_right).hom := funext fun x =>
    mul_one ((p.appLE U (⊤ ⊓ p ⁻¹ᵁ U) inf_le_right).hom x)
  rw [formula]
  exact e _ (top_inf_eq _)

end

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem exists_chowSES {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ] [IsIntegral Z] (D : ChowDatumProj πZ) :
    ∃ (Q : OModulePresheaf πZ) (_S : OModulePresheaf.SES (OModulePresheaf.unit πZ)
          (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0) Q),
      Q.IsCoherent ∧ Q.IsQuasicoherent ∧ Q.SupportedIn ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩
        := by
  let K := ProjSpace.stdCoverPullback D.ιN
  let f := (sectionClassHom D.p πZ K).comp (structuralMap D.p πZ)
  have iso : ∀ W ≤ D.U, Function.Bijective (f.app W) := by
    intro W h
    have := D.isIso_restrict h
    exact (sectionClass D.p πZ K W).bijective.comp (structuralMap_bijective D.p πZ (U := W))
  let S := cokernelSequence f (injective_on_dense f D.hU_dense fun W h => (iso W h).1)
  exact ⟨_, S, isCoherent_coker f (isCoherent_relHPresheaf_chow πZ D 0),
    isQuasicoherent_coker f (isQuasicoherent_relHPresheaf_chow πZ D 0) (isQuasicoherent_unit πZ),
    cokernel_support f iso⟩

end Leray

end AlgebraicGeometry.OModulePresheaf

attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
  DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II
  DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
  ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
  ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg
  ProjSpaceCech.GradedModule.acg ProjSpaceCech.GradedModule.Frac.setoid
  ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule
  ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero
  ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul
  ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup
  ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq
  ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj
  AlgebraicGeometry.OModulePresheaf.restrOpen_obj
  AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq
  AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj
  AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app
  AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj
  AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U
  AlgebraicGeometry.OModulePresheaf.sndHom_app DoubleComplex.Bounded.mk.injEq
  DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
  DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec
  DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq
  ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
  ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Hom.mk.injEq
