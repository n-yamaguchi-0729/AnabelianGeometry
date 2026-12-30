/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # Tensoring semilinear restriction maps -/

@[expose] public noncomputable section

universe u

open CategoryTheory TensorProduct
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

namespace AlgebraicGeometry.OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

variable (F G : OModulePresheaf π)

/-- An ordinary restriction is semilinear for the restriction of functions. -/
def sectionRes {U U' : V.Opens} (h : U ≤ U') :
    F.obj U' →ₛₗ[(V.presheaf.map (homOfLE h).op).hom] F.obj U where
  toAddHom := (F.res h).toAddHom
  map_smul' := F.res_smul h

/-- The base module structure on the tensor product of sections. -/
abbrev tensorObjModule (U : V.Opens) : Module R (F.obj U ⊗[Γ(V, U)] G.obj U) :=
  Module.compHom _ (Scheme.TwoAffineOpenCover.algebraOfHom π U).algebraMap

/-- Tensor the two semilinear restrictions. -/
def tensorResₛₗ {U U' : V.Opens} (h : U ≤ U') :=
  TensorProduct.map (F.sectionRes h) (G.sectionRes h)

theorem tensorResₛₗ_tmul {U U' : V.Opens} (h : U ≤ U') (x : F.obj U') (y : G.obj U') :
    F.tensorResₛₗ G h (x ⊗ₜ y) = F.res h x ⊗ₜ G.res h y :=
  TensorProduct.map_tmul (F.sectionRes h) (G.sectionRes h) x y

/-- Change both ends of a semilinear map to base-ring modules. -/
def tensorRes {U U' : V.Opens} (h : U ≤ U') :
    let := F.tensorObjModule G U
    let := F.tensorObjModule G U'
    F.obj U' ⊗[Γ(V, U')] G.obj U' →ₗ[R] F.obj U ⊗[Γ(V, U)] G.obj U :=
  let := F.tensorObjModule G U
  let := F.tensorObjModule G U'
  let := Scheme.TwoAffineOpenCover.algebraOfHom π U
  let := Scheme.TwoAffineOpenCover.algebraOfHom π U'
  { toAddHom := (F.tensorResₛₗ G h).toAddHom
    map_smul' := fun r x =>
      ((F.tensorResₛₗ G h).map_smulₛₗ
        ((Scheme.TwoAffineOpenCover.algebraOfHom π U').algebraMap r) x).trans
          (congrArg (fun a : Γ(V, U) => a • F.tensorResₛₗ G h x)
            ((Scheme.TwoAffineOpenCover.restrictAlgHom π h).commutes r)) }

/-- The base-linear maps out of a tensor chart are determined by pure tensors. -/
theorem tensorChart_ext (U : V.Opens) {P : Type u} [AddCommGroup P] [Module R P] :
    let := F.tensorObjModule G U
    ∀ f g : F.obj U ⊗[Γ(V, U)] G.obj U →ₗ[R] P,
      (∀ x y, f (x ⊗ₜ y) = g (x ⊗ₜ y)) → f = g := by
  intro _ f g gen
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact gen x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The objectwise tensor product with its restriction maps. -/
def tensor : OModulePresheaf π where
  obj U := F.obj U ⊗[Γ(V, U)] G.obj U
  addCommGroup _ := inferInstance
  module := F.tensorObjModule G
  moduleSections _ := inferInstance
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact IsScalarTower.of_compHom R Γ(V, U) (F.obj U ⊗[Γ(V, U)] G.obj U)
  res h := F.tensorRes G h
  res_smul h := (F.tensorResₛₗ G h).map_smulₛₗ
  res_refl U := by
    let := F.tensorObjModule G U
    refine tensorChart_ext F G U _ _ fun x y => ?_
    change F.res (le_refl U) x ⊗ₜ[Γ(V, U)] G.res (le_refl U) y = x ⊗ₜ y
    rw [res_refl_apply, res_refl_apply]
  res_comp {U T W} h k := by
    let := F.tensorObjModule G U
    let := F.tensorObjModule G W
    refine tensorChart_ext F G W _ _ fun x y => ?_
    change F.res (h.trans k) x ⊗ₜ[Γ(V, U)] G.res (h.trans k) y =
      F.res h (F.res k x) ⊗ₜ G.res h (G.res k y)
    rw [res_res, res_res]

theorem tensor_res_tmul {U U' : V.Opens} (h : U ≤ U') (x : F.obj U') (y : G.obj U') :
    (F.tensor G).res h (show (F.tensor G).obj U' from x ⊗ₜ y)
      = (show (F.tensor G).obj U from F.res h x ⊗ₜ G.res h y) := rfl

/-- The sectionwise left unitor is natural on the whole lattice of opens. -/
def tensorLeftUnit : Hom ((unit π).tensor F) F where
  app U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let m : ((unit π).tensor F).obj U →ₗ[Γ(V, U)] F.obj U :=
      (TensorProduct.lid Γ(V, U) (F.obj U)).toLinearMap
    m.restrictScalars R
  app_smul U := (TensorProduct.lid Γ(V, U) (F.obj U)).map_smul
  naturality {U T} h := by
    refine tensorChart_ext (unit π) F T _ _ fun r x => ?_
    exact (F.res_smul h r x).symm

theorem tensorLeftUnit_bijective (U : V.Opens) :
    Function.Bijective (F.tensorLeftUnit.app U) :=
  (TensorProduct.lid Γ(V, U) (F.obj U)).bijective

section Twist

variable (L : V.Modules)

/-- The tensor product with the presheaf of sections of the given sheaf of modules. -/
abbrev twist : OModulePresheaf π := F.tensor (toOModulePresheaf π L)

theorem twist_obj (U : V.Opens) : (F.twist L).obj U = (F.obj U ⊗[Γ(V, U)] Γ(L, U)) := rfl

end Twist

end AlgebraicGeometry.OModulePresheaf
