/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import Nyll.SchemeTheory.Sheaves.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleIsoLocallySurjective
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Mathlib.Util.WithWeakNamespace

public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumSequence

/-! # Transporting multiplication of Cartier ideals across sheafification -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite
open Stacks.SheafOfModules.TensorStalkRingedSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Both tensor products reflect the same tensor of presheaves into sheaves. -/
def toStacksTensor (M N : X.Modules) :
    M ⊗ N ≅ ((Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} X.sheaf).obj M).obj N :=
  (tensorIsoSheafify M N).symm ≪≫
    ((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).leftAdjointUniq
      (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf)).app (M.val ⊗ N.val)

local instance sectionScalars (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (op U)) := (P.obj (op U)).isModule

open scoped TensorProduct in
theorem toStacksTensor_apply (M N : X.Modules) (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    (toStacksTensor M N).hom.app U (tensorSections s t) =
      toTensorSheafSection X.toRingedSpace M N (op U)
        ((s : M.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : N.val.obj (op U))) := by
  let a := SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property
  let b := Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf
  let P := M.val ⊗ N.val
  have eq : tensorSectionsHom M N ≫
      (SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property).map (toStacksTensor M N).hom =
    b.unit.app P := by
    change a.homEquiv P (M ⊗ N) (tensorIsoSheafify M N).hom ≫ _ = _
    erw [← Adjunction.homEquiv_naturality_right]
    change a.homEquiv P _ ((tensorIsoSheafify M N).hom ≫
      (tensorIsoSheafify M N).inv ≫ (a.leftAdjointUniq b).hom.app P) = _
    erw [Iso.hom_inv_id_assoc]
    exact a.homEquiv_leftAdjointUniq_hom_app b P
  exact congrArg (fun g : P ⟶ _ => (g.app (op U)).hom
    ((s : M.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : N.val.obj (op U)))) eq

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Stacks.Divisors

variable {X : Scheme.{u}} {I J : X.IdealSheafData}

private theorem tensorToUnit_eq (I J : X.IdealSheafData) :
    (Modules.toStacksTensor I.module J.module).hom ≫ idealTensorToUnit I J =
      (I.moduleι ⊗ₘ J.moduleι) ≫ (λ_ (𝟙_ X.Modules)).hom := by
  apply Modules.tensor_hom_ext
  intro U s t
  change ((idealTensorToUnit I J).val.app (op U)).hom
    ((Modules.toStacksTensor I.module J.module).hom.app U (Modules.tensorSections s t)) =
    (λ_ (𝟙_ X.Modules)).hom.app U ((I.moduleι ⊗ₘ J.moduleι).app U (Modules.tensorSections s t))
  rw [Modules.tensorHom_app_tensorSections]
  rw [Modules.toStacksTensor_apply]
  exact (idealTensorToUnit_app_tmul I J U s t).trans
    (Modules.leftUnitor_hom_app_tensorSections (N := 𝟙_ X.Modules)
      (show Γ(X, U) from I.moduleι.app U s) (J.moduleι.app U t)).symm

/-- The other factor may be an arbitrary ideal. -/
theorem tensor_right_cartier (I : X.IdealSheafData) (hJ : J.IsInvertible) :
    ∃ μ : I.module ⊗ J.module ≅ (I * J).module,
      μ.hom ≫ (I * J).moduleι = (I.moduleι ⊗ₘ J.moduleι) ≫ (λ_ (𝟙_ X.Modules)).hom := by
  let e := Modules.toStacksTensor I.module J.module
  refine ⟨e ≪≫ idealTensorMulIso I J hJ.isInvertible_module.stacksLine, ?_⟩
  change (e.hom ≫ idealTensorMul I J) ≫ idealInclusion (I * J) = _
  erw [Category.assoc, idealTensorMul_comp_idealInclusion]
  exact tensorToUnit_eq I J

end AlgebraicGeometry.Scheme.IdealSheafData

end
