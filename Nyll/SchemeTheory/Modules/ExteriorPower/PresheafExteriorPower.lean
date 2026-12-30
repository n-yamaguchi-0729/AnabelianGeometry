/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseAlgebras
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymExtPowFunctorial
public import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

/-! # Sectionwise exterior powers

Use the Stacks presheaf of homogeneous pieces. For maps of presheaves,
identify its section maps with Mathlib's linear exterior maps on generators.
This lets the determinant comparison compute on arbitrary wedges.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace PresheafOfModules

variable {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable {M N P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}

/-- The exterior power at each object of the site. -/
abbrev exteriorPower (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  extPow (O := R) n M

namespace ExteriorPower

/-- The underlying abelian presheaf of exterior powers. -/
def presheafAb (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) :
    Cᵒᵖ ⥤ Ab.{u} :=
  extPowAb (O := R) n M

instance instModulePresheafAb (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (X : Cᵒᵖ) : Module ((R ⋙ forget₂ CommRingCat RingCat).obj X) ((presheafAb n M).obj X) :=
  extPowAbModule (O := R) n M X

/-- Scalar restriction along a morphism of the site. -/
abbrev moduleAlong (R : Cᵒᵖ ⥤ CommRingCat.{u}) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (A : Type u) [AddCommGroup A] [Module (R.obj Y) A] : Module (R.obj X) A :=
  Module.compHom A (R.map f).hom

section

variable (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y)

/-- The linear restriction map on exterior powers. -/
def mapₗ :
    let _ := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
    ⋀[R.obj X]^n (M.obj X) →ₗ[R.obj X] ⋀[R.obj Y]^n (M.obj Y) :=
  let _ := moduleAlong R f (⋀[R.obj Y]^n (M.obj Y))
  { toFun := extPowRestrict (O := R) n M f
    map_add' := map_add (extPowRestrict (O := R) n M f)
    map_smul' := fun r x => (exteriorPower n M).map_smul f r x }

lemma mapₗ_ιMulti (m : Fin n → M.obj X) :
    mapₗ n M f (exteriorPower.ιMulti (R.obj X) n m) =
      exteriorPower.ιMulti (R.obj Y) n (M := M.obj Y) (fun i => M.map f (m i)) :=
  Subtype.ext (ExteriorAlgebra.mapₛₗ_ιMulti (R.map f).hom (M.restrictₛₗ f) n m)

lemma mapₗ_smul (r : R.obj X) (x : ⋀[R.obj X]^n (M.obj X)) :
    mapₗ n M f (r • x) = R.map f r • mapₗ n M f x :=
  (exteriorPower n M).map_smul f r x

end

/-- The linear component of the induced map on sections. -/
abbrev appₗ (φ : M ⟶ N) (X : Cᵒᵖ) : M.obj X →ₗ[R.obj X] N.obj X :=
  (φ.app X).hom

@[simp] lemma appₗ_apply (φ : M ⟶ N) (X : Cᵒᵖ) (x : M.obj X) : appₗ φ X x = φ.app X x := rfl

lemma appₗ_id (X : Cᵒᵖ) : appₗ (𝟙 M) X = LinearMap.id := rfl

lemma appₗ_comp (φ : M ⟶ N) (ψ : N ⟶ P) (X : Cᵒᵖ) :
    appₗ (φ ≫ ψ) X = (appₗ ψ X).comp (appₗ φ X) := rfl

/-- The map on wedges induced by a morphism. -/
def wedgeMap (n : ℕ) (φ : M ⟶ N) (X : Cᵒᵖ) :
    (exteriorPower n M).obj X ⟶ (exteriorPower n N).obj X :=
  ModuleCat.ofHom (exteriorPower.map n (appₗ φ X))

private theorem wedgeMap_eq (n : ℕ) (φ : M ⟶ N) (X : Cᵒᵖ) :
    wedgeMap n φ X = (extPowMap (O := R) n φ).app X := by
  apply ModuleCat.hom_ext
  change exteriorPower.map n (appₗ φ X) =
    (show ⋀[R.obj X]^n (M.obj X) →ₗ[R.obj X] ⋀[R.obj X]^n (N.obj X) from
      ((extPowMap (O := R) n φ).app X).hom)
  apply exteriorPower.linearMap_ext
  ext m : 1
  change exteriorPower.map n (appₗ φ X) (exteriorPower.ιMulti (R.obj X) n m) = _
  rw [exteriorPower.map_apply_ιMulti]
  exact Subtype.ext (extPowMap_app_ιMulti (O := R) n φ X m
    (exteriorPower.ιMulti (R.obj X) n m) rfl).symm

end ExteriorPower

open ExteriorPower (wedgeMap wedgeMap_eq)

@[simp] lemma exteriorPower_map_ιMulti (n : ℕ) (M : PresheafOfModules.{u} (R ⋙ forget₂
  CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : Fin n → M.obj X) :
    ((exteriorPower n M).map f (show (exteriorPower n M).obj X from exteriorPower.ιMulti (R.obj
      X) n m) :
        ⋀[R.obj Y]^n (M.obj Y)) = exteriorPower.ιMulti (R.obj Y) n (M := M.obj Y) (fun i =>
          M.map f (m i)) :=
  ExteriorPower.mapₗ_ιMulti n M f m

/-- The induced morphism of exterior powers. -/
def exteriorPowerMap (n : ℕ) (φ : M ⟶ N) : exteriorPower n M ⟶ exteriorPower n N where
  app := wedgeMap n φ
  naturality {X Y} f := by
    rw [wedgeMap_eq, wedgeMap_eq]
    exact (extPowMap (O := R) n φ).naturality f

lemma exteriorPowerMap_eq (n : ℕ) (φ : M ⟶ N) :
    exteriorPowerMap n φ = extPowMap (O := R) n φ :=
  PresheafOfModules.hom_ext (wedgeMap_eq n φ)

lemma exteriorPowerMap_app_ιMulti (n : ℕ) {M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat
  RingCat)}
    (φ : M ⟶ N) (X : Cᵒᵖ) (m : Fin n → M.obj X) :
    ((exteriorPowerMap n φ).app X (show (exteriorPower n M).obj X from exteriorPower.ιMulti
      (R.obj X) n m) :
      ⋀[R.obj X]^n (N.obj X)) = exteriorPower.ιMulti (R.obj X) n (fun i => φ.app X (m i)) :=
  exteriorPower.map_apply_ιMulti (R := R.obj X) _ _

variable (R) in
/-- Exterior power as a functor on module presheaves. -/
def exteriorPowerFunctor (n : ℕ) :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) where
  obj := exteriorPower n
  map := exteriorPowerMap n
  map_id A := (exteriorPowerMap_eq n (𝟙 A)).trans (extPowMap_id (O := R) n A)
  map_comp φ ψ := by
    simp only [exteriorPowerMap_eq, extPowMap_comp]

end PresheafOfModules
