/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

/-! # The tensorator on sections coming from presheaves

The monoidal adjunction relates the two tensorators to the unit.
Composing with the forward tensorator cancels the inverse one.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite TensorProduct AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_sheafify_mu_app_tensorSections

local instance presheafSectionsModule {X : Scheme.{u}}
    (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (op U)) := (P.obj (op U)).isModule

namespace AlgebraicGeometry.Scheme.Modules.SheafifyMu

variable {X : Scheme.{u}}

/-- Forget the sheaf condition on modules. -/
abbrev ι (X : Scheme.{u}) : X.Modules ⥤ X.PresheafOfModules :=
  SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property

/-- The sheafification adjunction. -/
abbrev adj (X : Scheme.{u}) : Modules.sheafify X ⊣ ι X :=
  SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property

local instance underlyingLax (X : Scheme.{u}) : (ι X).LaxMonoidal :=
  (adj X).rightAdjointLaxMonoidal

variable (L M : X.Modules)

/-- The comparison between the sheafified tensor product and the sheaf tensor product. -/
def sheafifyTensorIso :
    (Modules.sheafify X).obj ((ι X).obj L ⊗ (ι X).obj M) ≅ L ⊗ M :=
  tensorIsoSheafify L M

variable {L M}

lemma sheafify_map_val_app_unit {P P' : X.PresheafOfModules} (g : P ⟶ P') (V : (X.Opens)ᵒᵖ) (z :
  P.obj V) :
    (((Modules.sheafify X).map g).val.app V) (((adj X).unit.app P).app V z) =
      ((adj X).unit.app P').app V (g.app V z) := by
  exact congrArg (fun f : P ⟶ (ι X).obj ((Modules.sheafify X).obj P') => f.app V z)
    ((adj X).unit.naturality g).symm

/-- The tensor of unit maps followed by both comparison maps is again a unit. -/
lemma unit_tensor_comp (P Q : X.PresheafOfModules) :
    ((adj X).unit.app P ⊗ₘ (adj X).unit.app Q) ≫
      Functor.LaxMonoidal.μ (ι X) ((Modules.sheafify X).obj P) ((Modules.sheafify X).obj Q) ≫
      (ι X).map (Functor.LaxMonoidal.μ (Modules.sheafify X) P Q) =
        (adj X).unit.app (P ⊗ Q) := by
  have : (adj X).IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  erw [← Category.assoc, ← (adj X).unit_app_tensor_comp_map_δ, Category.assoc,
    ← Functor.map_comp, Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id, Category.comp_id]

lemma map_tensorHom_unit_comp (P Q : X.PresheafOfModules) :
    (Modules.sheafify X).map ((adj X).unit.app P ⊗ₘ (adj X).unit.app Q) ≫
      (sheafifyTensorIso ((Modules.sheafify X).obj P) ((Modules.sheafify X).obj Q)).hom ≫
        Functor.LaxMonoidal.μ (Modules.sheafify X) P Q = 𝟙 _ := by
  apply ((adj X).homEquiv (P ⊗ Q) ((Modules.sheafify X).obj (P ⊗ Q))).injective
  erw [Adjunction.homEquiv_id, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  exact unit_tensor_comp P Q

theorem sheafify_μ_app_tensorSections (P Q : X.PresheafOfModules) {U : X.Opens}
    (x : P.obj (op U)) (y : Q.obj (op U)) :
    (Functor.LaxMonoidal.μ (Modules.sheafify X) P Q).app U
      (Modules.tensorSections (L := (Modules.sheafify X).obj P) (M := (Modules.sheafify X).obj Q)
        (((adj X).unit.app P).app (op U) x) (((adj X).unit.app Q).app (op U) y)) =
    ((adj X).unit.app (P ⊗ Q)).app (op U) (x ⊗ₜ[Γ(X, U)] y) := by
  exact congrArg (fun f : P ⊗ Q ⟶ (ι X).obj ((Modules.sheafify X).obj (P ⊗ Q)) =>
    f.app (op U) (x ⊗ₜ[Γ(X, U)] y)) (unit_tensor_comp P Q)

end AlgebraicGeometry.Scheme.Modules.SheafifyMu

open AlgebraicGeometry.Scheme.Modules.SheafifyMu in
theorem _root_.AlgebraicGeometry.Scheme.Modules.sheafify_mu_app_tensorSections {X :
  AlgebraicGeometry.Scheme.{u}} (P Q : X.PresheafOfModules) {U : X.Opens}
    (x : P.obj (Opposite.op U)) (y : Q.obj (Opposite.op U)) :
    (Functor.LaxMonoidal.μ (AlgebraicGeometry.Scheme.Modules.sheafify X) P Q).app U
      (AlgebraicGeometry.Scheme.Modules.tensorSections
        (L := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj P)
        (M := (AlgebraicGeometry.Scheme.Modules.sheafify X).obj Q)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
            (Opposite.op U) x)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app
            (Opposite.op U) y)) =
    ((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app (P ⊗ Q)).app
        (Opposite.op U)
      (x ⊗ₜ[Γ(X, U)] y) :=
  sheafify_μ_app_tensorSections P Q x y

end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_sheafify_mu_app_tensorSections
