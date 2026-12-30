/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualKernel
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassInjective
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassMapMul
public import Nyll.JacobianVarieties.Picard.Deformation.PicardRepresentabilityKerPointsToRigKerBijective
public import Nyll.JacobianVarieties.Picard.Deformation.PicardRepresentabilityKerPointsToRigKerMul

/-! # Evaluating the Picard kernel in first Čech cohomology -/

@[expose] public noncomputable section

open CategoryTheory NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  {ε : SchemeHomOver (𝟙 (Spec (.of K))) c} {D : RelativePic0Designation K c}
  (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (hc : (hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)).IsCommutative)
  {V : C.TwoAffineOpenCover} {δ : RigKerDualNumber c ε K → H1StructureSheaf c K V}
  (hδ : IsDeformationClassMap c ε K V δ)

local notation "G" => hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)

/-- Evaluate the actual point of the Picard kernel through its Poincaré representative. -/
def tangentClass : tangentKernel G hc →+ H1StructureSheaf c K V :=
  AddMonoidHom.mk' (fun x => δ (hD.kerPointsToRigKer K (tangentKernelPoint G hc x))) <| by
    intro a b
    have hm := hD.kerPointsToRigKer_mul K (tangentKernelPoint G hc a)
      (tangentKernelPoint G hc b) (tangentKernelPoint G hc (a + b)).property
    exact (congrArg δ hm).trans (hδ.map_mul _ _)

theorem tangentClass_injective : Function.Injective (tangentClass hD hc hδ) :=
  hδ.injective.comp ((hD.kerPointsToRigKer_bijective K).injective.comp
    (tangentKernelPoint_injective G hc))

end AlgebraicGeometry.RelPicard
