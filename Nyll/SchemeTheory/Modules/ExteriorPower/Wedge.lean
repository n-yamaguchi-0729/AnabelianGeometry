/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import StacksFrontier.LinearAlgebra.ExteriorPower.Wedge
import Mathlib.Tactic.CategoryTheory.Reassoc

/-! # Wedging a section on the right

Use the Stacks wedge product in bidegree (n, 1). Restriction is the
semilinear exterior algebra map, so it preserves the product. The
monoidal reflector then transports this pairing to sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace exteriorPower

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- Right exterior multiplication by a vector. -/
def mulVec (n : ℕ) : ⋀[R]^n M →ₗ[R] M →ₗ[R] ⋀[R]^(n + 1) M :=
  (wedgeMul n 1).compl₂ (oneEquiv R M).symm.toLinearMap

lemma mulVec_apply (n : ℕ) (x : ⋀[R]^n M) (m : M) :
    mulVec R M n x m = wedgeMul n 1 x ((oneEquiv R M).symm m) := rfl

lemma mulVec_ιMulti (n : ℕ) (v : Fin n → M) (m : M) :
    mulVec R M n (ιMulti R n v) m = ιMulti R (n + 1) (Fin.append v (fun _ : Fin 1 => m)) := by
  rw [mulVec_apply, oneEquiv_symm_apply]
  exact wedgeMul_ιMulti n 1 v _

variable {R M} in
lemma map_mulVec {N : Type u} [AddCommGroup N] [Module R N] (n : ℕ) (f : M →ₗ[R] N)
    (x : ⋀[R]^n M) (m : M) :
    map (n + 1) f (mulVec R M n x m) = mulVec R N n (map n f x) (f m) := by
  have one : map 1 f ∘ (oneEquiv R M).symm = (oneEquiv R N).symm ∘ f := by
    funext y
    rw [Function.comp_apply, oneEquiv_symm_apply, map_apply_ιMulti,
      Function.comp_apply, oneEquiv_symm_apply]; rfl
  exact (wedgeMul_map n 1 f x ((oneEquiv R M).symm m)).trans
    (congrArg (wedgeMul n 1 (map n f x)) (congrFun one m))

end exteriorPower

namespace PresheafOfModules

variable {C : Type*} [Category C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} (n : ℕ)
variable (P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

namespace ExteriorPower

lemma mapₗ_mulVec {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ⋀[R.obj X]^n (P.obj X)) (m : P.obj X) :
    mapₗ (n + 1) P f (exteriorPower.mulVec (R.obj X) (P.obj X) n x m) =
      exteriorPower.mulVec (R.obj Y) (P.obj Y) n (mapₗ n P f x) (P.map f m) := by
  erw [exteriorPower.mulVec_apply, exteriorPower.mulVec_apply,
    exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply]
  apply Subtype.ext
  let ρ := ExteriorAlgebra.mapₛₗ (R.map f).hom (P.restrictₛₗ f)
  let v : Fin 1 → P.obj X := fun _ => m
  exact (map_mul ρ x.val (ExteriorAlgebra.ιMulti (R.obj X) 1 v)).trans
    (congrArg (ρ x.val * ·)
      (ExteriorAlgebra.mapₛₗ_ιMulti (R.map f).hom (P.restrictₛₗ f) 1 v))

end ExteriorPower

/-- The component of exterior multiplication on an object of the site. -/
abbrev ExteriorPower.mulVecObj (X : Cᵒᵖ) :
    (exteriorPower n P).obj X →ₗ[R.obj X] P.obj X →ₗ[R.obj X]
      (exteriorPower (n + 1) P).obj X := by
  let src : (exteriorPower n P).obj X →ₗ[R.obj X] ⋀[R.obj X]^n (P.obj X) :=
    (extPowSections (O := R) n P X).toLinearMap
  let dst : ⋀[R.obj X]^(n + 1) (P.obj X) →ₗ[R.obj X] (exteriorPower (n + 1) P).obj X :=
    (extPowSections (O := R) (n + 1) P X).symm.toLinearMap
  exact ((exteriorPower.mulVec (R.obj X) (P.obj X) n).comp src).compr₂ dst

/-- Exterior multiplication on module presheaves. -/
def wedgeVec : exteriorPower n P ⊗ P ⟶ exteriorPower (n + 1) P where
  app X := by
    let l := TensorProduct.lift (ExteriorPower.mulVecObj n P X)
    exact ModuleCat.ofHom (X := (exteriorPower n P ⊗ P).obj X)
      (Y := (exteriorPower (n + 1) P).obj X) l
  naturality f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    exact fun x m => (ExteriorPower.mapₗ_mulVec n P f x m).symm

variable {P} in
lemma wedgeVec_naturality {Q : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (φ : P ⟶ Q)
  :
    (exteriorPowerMap n φ ⊗ₘ φ) ≫ wedgeVec n Q = wedgeVec n P ≫ exteriorPowerMap (n + 1) φ := by
  refine PresheafOfModules.hom_ext fun X => ?_
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x m
  exact (exteriorPower.map_mulVec n (ExteriorPower.appₗ φ X) x m).symm

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (n : ℕ)

/-- Sheafifying the underlying presheaf recovers a module sheaf. -/
abbrev sheafifyValIso (M : X.Modules) : (sheafify X).obj M.val ≅ M :=
  (asIso (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).counit).app M

@[reassoc]
lemma sheafifyValIso_hom_naturality {M N : X.Modules} (φ : M ⟶ N) :
    (Scheme.Modules.sheafify X).map φ.val ≫ (sheafifyValIso N).hom = (sheafifyValIso M).hom ≫ φ :=
  (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).counit.naturality φ

@[reassoc]
lemma sheafifyValIso_inv_naturality {M N : X.Modules} (φ : M ⟶ N) :
    φ ≫ (sheafifyValIso N).inv = (sheafifyValIso M).inv ≫ (Scheme.Modules.sheafify X).map φ.val :=
  (asIso (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).counit).inv.naturality φ

lemma det_eq (M : X.Modules) :
    Scheme.Modules.det n M = (Scheme.Modules.sheafify X).obj ((presheafExteriorPower X n).obj M.val)
        := rfl

lemma exteriorPower_map_eq {M N : X.Modules} (φ : M ⟶ N) :
    (sheafifiedExteriorPower X n).map φ =
      (Scheme.Modules.sheafify X).map ((presheafExteriorPower X n).map
        φ.val) := rfl

/-- Exterior multiplication on module sheaves. -/
def wedgeVec (M : X.Modules) : det n M ⊗ M ⟶ det (n + 1) M :=
  (det n M ◁ (sheafifyValIso M).inv) ≫
    (Functor.LaxMonoidal.μ (sheafify X) ((presheafExteriorPower X n).obj M.val) M.val ≫
      (sheafify X).map (PresheafOfModules.wedgeVec n M.val))

lemma whiskerRight_exteriorPower_map_comp_wedgeVec {M N : X.Modules} (φ : M ⟶ N) :
    ((sheafifiedExteriorPower X n).map φ ▷ N) ≫ wedgeVec n N =
      (Scheme.Modules.det n M ◁ (sheafifyValIso N).inv) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.sheafify X) ((presheafExteriorPower X n).obj M.val)
            N.val ≫
          (Scheme.Modules.sheafify X).map
            (((presheafExteriorPower X n).map φ.val ▷ N.val) ≫ PresheafOfModules.wedgeVec n N.val)
                := by
  let F := sheafify X
  let f := (presheafExteriorPower X n).map φ.val
  have h := Functor.LaxMonoidal.μ_natural_left F f N.val
  unfold wedgeVec
  erw [← whisker_exchange_assoc, exteriorPower_map_eq, reassoc_of% h, Functor.map_comp]
  rfl

private lemma wedgeVec_square {M N : X.Modules} (φ : M ⟶ N) :
    ((sheafifiedExteriorPower X n).map φ ⊗ₘ φ) ≫ (det n N ◁ (sheafifyValIso N).inv) =
      (det n M ◁ (sheafifyValIso M).inv) ≫
        ((sheafify X).map ((presheafExteriorPower X n).map φ.val) ⊗ₘ
          (sheafify X).map φ.val) := by
    erw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, sheafifyValIso_inv_naturality]
    rfl

private lemma natural_tensor_composite {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {A B A' B' E E' : C} {P Q : D} (f : A ⟶ A') (g : B ⟶ B') (h : E ⟶ E')
    (p : P ⟶ Q) (u : P ⟶ F.obj A ⊗ F.obj B) (v : Q ⟶ F.obj A' ⊗ F.obj B')
    (a : A ⊗ B ⟶ E) (b : A' ⊗ B' ⟶ E')
    (square : p ≫ v = u ≫ (F.map f ⊗ₘ F.map g)) (nat : (f ⊗ₘ g) ≫ b = a ≫ h) :
    p ≫ v ≫ Functor.LaxMonoidal.μ F A' B' ≫ F.map b =
      (u ≫ Functor.LaxMonoidal.μ F A B ≫ F.map a) ≫ F.map h := by
  rw [← Category.assoc, square, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
    ← F.map_comp, nat, F.map_comp, Category.assoc, Category.assoc]

lemma wedgeVec_naturality {M N : X.Modules} (φ : M ⟶ N) :
    ((sheafifiedExteriorPower X n).map φ ⊗ₘ φ) ≫ wedgeVec n N =
      wedgeVec n M ≫ (sheafifiedExteriorPower X (n + 1)).map φ
        := by
  exact natural_tensor_composite (sheafify X) ((presheafExteriorPower X n).map φ.val)
    φ.val ((presheafExteriorPower X (n + 1)).map φ.val) ((sheafifiedExteriorPower X n).map φ ⊗ₘ φ)
    (det n M ◁ (sheafifyValIso M).inv) (det n N ◁ (sheafifyValIso N).inv)
    (PresheafOfModules.wedgeVec n M.val) (PresheafOfModules.wedgeVec n N.val)
    (wedgeVec_square n φ) (PresheafOfModules.wedgeVec_naturality n φ.val)

end AlgebraicGeometry.Scheme.Modules
