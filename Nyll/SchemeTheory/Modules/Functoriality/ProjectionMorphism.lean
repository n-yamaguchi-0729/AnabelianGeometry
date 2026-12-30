/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import StacksFrontier.AlgebraicGeometry.ProjectionFormula.FiniteFree
public import StacksFrontier.CategoryTheory.Adjunction.ProjectionUnitNatTrans

/-!
# Projection on finite free sheaves

Specialize the projection transformation at the structure sheaf. Its component on
the unit is detected after applying the inverse of the pullback unit constraint.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory PullbackInternalHom

namespace AlgebraicGeometry.Scheme.Modules

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- Express the tensor comparison in the curried convention used by Stacks. -/
def tensorComparison :
    Functor.uncurry.obj (tensoringLeft X.Modules) ⋙ pullback i ≅
      (pullback i).prod (pullback i) ⋙ Functor.uncurry.obj (tensoringLeft Z.Modules) :=
  NatIso.ofComponents (fun P => (Functor.Monoidal.μIso (pullback i) P.1 P.2).symm)
    (fun {_ _} f => by
      have h := (Functor.OplaxMonoidal.δ_natural (pullback i) f.1 f.2).symm
      rw [tensorHom_def, tensorHom_def] at h
      exact h)

/-- The projection formula comparison, natural in the second factor. -/
def projectionTransformation :
    tensorLeft ((pushforward i).obj (𝟙_ Z.Modules)) ⟶ pullback i ⋙ pushforward i :=
  projectionUnitNatTrans (pullbackPushforwardAdjunction i) (tensoringLeft X.Modules)
    (tensoringLeft Z.Modules) (tensorComparison i) (𝟙_ Z.Modules) (leftUnitorNatIso Z.Modules)

/-- Project the tensor product along the direct image of the structure sheaf. -/
def projectionMorphism (F : X.Modules) :
    (pushforward i).obj (𝟙_ Z.Modules) ⊗ F ⟶ (pushforward i).obj ((pullback i).obj F) :=
  (projectionTransformation i).app F

/-- Transpose the projection to the source scheme. -/
def projectionMorphismMate (F : X.Modules) :
    (pullback i).obj ((pushforward i).obj (𝟙_ Z.Modules) ⊗ F) ⟶ (pullback i).obj F :=
  ((pullbackPushforwardAdjunction i).homEquiv _ _).symm (projectionMorphism i F)

theorem projectionMorphism_def (F : X.Modules) :
    projectionMorphism i F = ((pullbackPushforwardAdjunction i).homEquiv _ _)
      (projectionMorphismMate i F) :=
  (Equiv.apply_symm_apply _ _).symm

theorem pullback_map_projectionMorphism_comp_counit (F : X.Modules) :
    (pullback i).map (projectionMorphism i F) ≫
      (pullbackPushforwardAdjunction i).counit.app ((pullback i).obj F) =
        projectionMorphismMate i F :=
  (Adjunction.homEquiv_counit (adj := pullbackPushforwardAdjunction i)
    (g := projectionMorphism i F)).symm

theorem projectionMorphismMate_def (F : X.Modules) :
    projectionMorphismMate i F =
      (Functor.Monoidal.μIso (pullback i) ((pushforward i).obj (𝟙_ Z.Modules)) F).inv ≫
        ((pullbackPushforwardAdjunction i).counit.app (𝟙_ Z.Modules) ▷ (pullback i).obj F) ≫
          (λ_ ((pullback i).obj F)).hom := by
  erw [← pullback_map_projectionMorphism_comp_counit, projectionMorphism,
    projectionTransformation, projectionUnitNatTrans_app, projectionUnitMap,
    Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
    map_adjunctionTensorMap_comp_counit_assoc]
  simp only [Functor.uncurry_obj_map]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem projectionMorphism_naturality {F F' : X.Modules} (φ : F ⟶ F') :
    projectionMorphism i F ≫ (pushforward i).map ((pullback i).map φ) =
      ((pushforward i).obj (𝟙_ Z.Modules) ◁ φ) ≫ projectionMorphism i F' :=
  ((projectionTransformation i).naturality φ).symm

private theorem projectionUnit :
    IsIso (projectionMorphism i (𝟙_ X.Modules)) := by
  let v := (Functor.Monoidal.εIso (pullback i)).inv
  have h : projectionMorphism i (𝟙_ X.Modules) ≫ (pushforward i).map v =
      (ρ_ ((pushforward i).obj (𝟙_ Z.Modules))).hom := by
    apply ((pullbackPushforwardAdjunction i).homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
      Category.assoc, Adjunction.counit_naturality, ← Category.assoc,
      pullback_map_projectionMorphism_comp_counit, projectionMorphismMate_def,
      Category.assoc, Category.assoc]
    rw [← leftUnitor_naturality, unitors_equal]
    erw [← whisker_exchange_assoc, rightUnitor_naturality, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.μIso_inv]
    simp only [v, Functor.Monoidal.εIso_inv, Category.assoc]
    rfl
  have : IsIso (projectionMorphism i (𝟙_ X.Modules) ≫ (pushforward i).map v) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((pushforward i).map v)

open CategoryTheory.Limits in
theorem isIso_projectionMorphism_of_iso_free {n : ℕ} (F : X.Modules)
    (e : F ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) :
    IsIso (projectionMorphism i F) := by
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  let units : Fin n → X.Modules := fun _ => 𝟙_ X.Modules
  let presentation : F ≅ ⨁ units :=
    e ≪≫ Limits.Sigma.reindex (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n) units ≪≫
      (biproduct.isoCoproduct units).symm
  let T := tensorLeft ((pushforward i).obj (𝟙_ Z.Modules))
  have : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  have : T.Additive := Functor.additive_of_preservesBinaryBiproducts T
  apply (NatTrans.isIso_app_iff_of_iso (projectionTransformation i) presentation).mpr
  exact Stacks.AffineProjectionFormula.isIso_app_biproduct (projectionTransformation i)
    units (fun _ => projectionUnit i)

end AlgebraicGeometry.Scheme.Modules
