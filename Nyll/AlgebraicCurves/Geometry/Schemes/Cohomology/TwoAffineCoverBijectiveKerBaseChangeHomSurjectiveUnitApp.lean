/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Flat.Prod
public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordProjectiveKer
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfBaseChangeEquiv
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv
import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineEulerCharacteristicConstancy
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleSectionsBaseChange

/-! # Lifting global sections through a quotient of the base

The first cohomology comparison detects fibrewise surjectivity. In degree
zero, the formula for the kernel comparison on pure tensors identifies the
unit on global sections with extension of scalars.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem bijective_kerBaseChangeHom_and_surjective_unit_app_of_subsingleton_H1
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)
    (c : X ⟶ Spec (.of R)) [IsProper c] [Flat c] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (hfib : ∀ (K : Type u) [Field K] [Algebra R K],
      Subsingleton ((𝒱.pullback c K).sectionsOf (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R
          K))
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
            M)).H1) :
    Module.Finite R (𝒱.sectionsOf c M).H0 ∧ Module.Projective R (𝒱.sectionsOf c M).H0 ∧
    (∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (TwoChartCech.kerBaseChangeHom (𝒱.sectionsOf c M).cechDiff A)) ∧
    (∀ (A : Type u) [CommRing A] [Algebra R A], Function.Surjective (algebraMap R A) →
      Function.Surjective
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤).hom) := by
  let S := 𝒱.sectionsOf c M
  have line : Scheme.Modules.IsInvertible M := ⟨htriv⟩
  obtain ⟨src, dst, cycles, classes⟩ := 𝒱.flatFiniteCech c M line
  have : Module.Finite R (LinearMap.ker S.cechDiff) := cycles
  have : Module.Finite R (S.M01 ⧸ LinearMap.range S.cechDiff) := classes
  have fibre (K : Type u) [Field K] [Algebra R K] : Function.Surjective
    (S.cechDiff.baseChange K) := by
    obtain ⟨⟨e⟩, _⟩ := 𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial c M htriv K
    have vanishes : Subsingleton (K ⊗[R] S.H1) := e.toEquiv.subsingleton_congr.mp (hfib K)
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    exact (S.cechDiff.cokernelBaseChangeEquiv K).toEquiv.subsingleton_congr.mpr vanishes
  obtain ⟨projective, compare, _⟩ :=
    TwoChartCech.Mumford.projective_ker_of_fibre_surjective S.cechDiff fibre
  refine ⟨cycles, projective, compare, fun A _ _ onto => ?_⟩
  let p := Limits.pullback.fst c (specMap R A)
  let d := Limits.pullback.snd c (specMap R A)
  let N := (Scheme.Modules.pullback p).obj M
  let T := (𝒱.pullback c A).sectionsOf d N
  obtain ⟨l, r, b, hl, hr, ul, ur, _⟩ :=
    𝒱.exists_sectionsOf_baseChange_equiv_of_locallyTrivial c M htriv A
  obtain ⟨ker, pair, _⟩ := S.compare_after_extension T l r b hl hr
  let := moduleSectionsOfHom c M ⊤
  let := moduleSectionsOfHom d N ⊤
  obtain ⟨source, hs⟩ := 𝒱.exists_linearEquiv_sectionsOf_H0 c M
  obtain ⟨target, ht⟩ := (𝒱.pullback c A).exists_linearEquiv_sectionsOf_H0 d N
  have surj := ker.surjective.comp ((compare A).surjective.comp
    ((TensorProduct.mk_surjective R (LinearMap.ker S.cechDiff) A onto).comp source.surjective))
  intro y
  obtain ⟨s, preimage⟩ := surj (target y)
  refine ⟨s, target.injective (Eq.trans ?_ preimage)⟩
  apply Subtype.ext
  simp only [Function.comp_apply]
  erw [ht, pair, hs, ul, ur]
  exact Prod.ext
    (Stacks.Cech.pullbackSections_map p M (le_top : 𝒱.U0 ≤ ⊤) s).symm
    (Stacks.Cech.pullbackSections_map p M (le_top : 𝒱.U1 ≤ ⊤) s).symm

end AlgebraicGeometry.Scheme.TwoAffineOpenCover


attribute [-instance]
  AlgebraicGeometry.OModulePresheaf.isScalarTower
  AlgebraicGeometry.OModulePresheaf.module
  AlgebraicGeometry.OModulePresheaf.addCommGroup
  AlgebraicGeometry.OModulePresheaf.moduleSections
  AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
  AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
  AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltd_modΓ
  AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ
  AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp
  AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
  AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltd_smul
  AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower
  AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul
  AlgebraicGeometry.OModulePresheaf.Leray.biC_module
  DoubleComplex.instModuleE₂I
  DoubleComplex.Bounded.modR
  DoubleComplex.instModuleE₂II
  DoubleComplex.instAddCommGroupE₂II
  DoubleComplex.Bounded.abGrp
  DoubleComplex.instAddCommGroupE₂I
  AlgebraicGeometry.ChowDatum.hι_closed
  AlgebraicGeometry.ChowDatumProj.hιN_closed
  AlgebraicGeometry.ChowDatumProj.hp_proper
  AlgebraicGeometry.ChowDatum.hp_isoU
  AlgebraicGeometry.ChowDatum.hp_proper
  AlgebraicGeometry.ProjSpace.algebraAway
  AlgebraicGeometry.ProjSpace.instIsProperProdOverπ
  AlgebraicGeometry.ChowDatumProj.hp_isoU
  AlgebraicGeometry.ProjSpace.isProper_π
  AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
  ProjSpaceCech.GradedModule.H.module
  ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance]
  ProjSpaceCech.GradedModule.sec.instAdd
  ProjSpaceCech.GradedModule.sec.instNeg
  ProjSpaceCech.GradedModule.acg
  ProjSpaceCech.GradedModule.Frac.setoid
  ProjSpaceCech.GradedModule.modR
  ProjSpaceCech.GradedModule.sec.instModule
  ProjSpaceCech.GradedModule.sec.instAddCommGroup
  ProjSpaceCech.GradedModule.sec.instZero
  ProjSpaceCech.GradedModule.Presentation.fJ
  ProjSpaceCech.GradedModule.sec.instSMul
  ProjSpaceCech.Twist.H.module
  ProjSpaceCech.Idx.instFintype
  ProjSpaceCech.Twist.H.addCommGroup
  ProjSpaceCech.Idx.instDecidableEq
  ProjSpaceCech.Twist.Mon.instDecidableEq
  ProjSpaceCech.Twist.cochain.instAddCommGroup
  ProjSpaceCech.Twist.cochain.instModule
attribute [-simp]
  AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq
  AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec
  AlgebraicGeometry.OModulePresheaf.mk.injEq
  TwoChartCech.Mumford.dK_apply
  TwoChartCech.Mumford.ι0_apply
  TwoChartCech.Mumford.ι1_apply
  TwoChartCech.KerCoprod.dK_apply
  TwoChartCech.KerCoprod.ι1_apply
  TwoChartCech.KerCoprod.ι0_apply
  AlgebraicGeometry.OModulePresheaf.prod_obj
  AlgebraicGeometry.OModulePresheaf.restrOpen_obj
  AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq
  AlgebraicGeometry.OModulePresheaf.pushforward_obj
  AlgebraicGeometry.OModulePresheaf.im_obj
  AlgebraicGeometry.OModulePresheaf.pow_obj
  AlgebraicGeometry.OModulePresheaf.fstHom_app
  AlgebraicGeometry.OModulePresheaf.ker_obj
  AlgebraicGeometry.OModulePresheaf.coker_obj
  AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U
  AlgebraicGeometry.OModulePresheaf.sndHom_app
  AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq
  AlgebraicGeometry.OModulePresheaf.Hom.id_app
  AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply
  AlgebraicGeometry.OModulePresheaf.AffHom.comp_app
  AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec
  AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
  AlgebraicGeometry.OModulePresheaf.AffHom.id_app
  AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec
  AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
  AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
  AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec
  AlgebraicGeometry.OModulePresheaf.Hom.comp_app
  AlgebraicGeometry.OModulePresheaf.SES.mk.injEq
  AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq
  AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply
  AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq
  AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U
  AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U
attribute [-simp]
  AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq
  AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
  DoubleComplex.Bounded.mk.injEq
  DoubleComplex.Bounded.mk.sizeOf_spec
  DoubleComplex.Convergence.mk.injEq
  DoubleComplex.Convergence.mk.sizeOf_spec
  DoubleComplex.SubQuot.mk.sizeOf_spec
  DoubleComplex.SubQuot.mk.injEq
  AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec
  AlgebraicGeometry.ChowDatum.mk.sizeOf_spec
  AlgebraicGeometry.ChowDatumProj.mk.injEq
  AlgebraicGeometry.ChowDatum.mk.injEq
  ProjSpaceCech.GradedModule.mk.injEq
  ProjSpaceCech.GradedModule.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Presentation.mk.injEq
  ProjSpaceCech.GradedModule.Frac.mk.injEq
  ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Hom.shift_toLinearMap
  ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec
  ProjSpaceCech.GradedModule.Hom.mk.injEq
