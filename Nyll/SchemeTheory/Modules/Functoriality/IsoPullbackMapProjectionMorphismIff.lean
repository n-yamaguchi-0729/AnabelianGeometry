/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorUnitObjIsoHomAppPullbackLocalSectionUnitSection
public import Nyll.SchemeTheory.Modules.Functoriality.ProjectionMorphism
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeIsomorphism
public import Nyll.SchemeTheory.Modules.Sections.IhomSections

/-! # Projection formula under base change

The direct image of the unit acts on the direct image of every module.
Base change intertwines these actions, including when the square is
not cartesian. Applying this to a unit of adjunction gives the comparison
of projection morphisms.
-/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

@[expose] public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections

variable {Z X W Y : Scheme.{u}} {i : Z ⟶ X} {j : W ⟶ Y} {p : Y ⟶ X} {q : W ⟶ Z}

namespace ProjectionBaseChange

private theorem action (i : Z ⟶ X) (F : X.Modules) {V : X.Opens}
    (a : Γ((Modules.pushforward i).obj (𝟙_ Z.Modules), V)) (s : Γ(F, V)) :
    (projectionMorphism i F).app V (tensorSections a s) =
      ((show Γ(Z, i ⁻¹ᵁ V) from a) • pullbackLocalSection i s :
        Γ((Modules.pullback i).obj F, i ⁻¹ᵁ V)) := by
  rw [projectionMorphism_def, ← app_pullbackLocalSection, projectionMorphismMate_def]
  change (λ_ ((Modules.pullback i).obj F)).hom.app _
    ((((pullbackPushforwardAdjunction i).counit.app (𝟙_ Z.Modules)) ▷
      (Modules.pullback i).obj F).app _
        ((pullbackTensorObjIso i _ F).hom.app _ (pullbackLocalSection i (tensorSections a s)))) = _
  rw [pullbackTensorObjIso_hom_app_pullbackLocalSection, whiskerRight_app_tensorSections,
    counit_app_pullbackLocalSection]
  exact leftUnitor_hom_app_tensorSections (show Γ(Z, i ⁻¹ᵁ V) from a) (pullbackLocalSection i s)

variable (h : q ≫ i = j ≫ p)

private noncomputable def scalars :
    (Modules.pullback p).obj ((Modules.pushforward i).obj (𝟙_ Z.Modules)) ⟶
      (Modules.pushforward j).obj (𝟙_ W.Modules) :=
  (baseChangeNatTrans h).app _ ≫ (Modules.pushforward j).map (pullbackTensorUnitObjIso q).hom

private theorem intertwine (M : Z.Modules) (V : X.Opens)
    (a : Γ((Modules.pushforward i).obj (𝟙_ Z.Modules), V))
    (t : Γ((Modules.pushforward i).obj M, V)) :
    ((baseChangeNatTrans h).app M).app (p ⁻¹ᵁ V)
        (pullbackLocalSection p (L := (Modules.pushforward i).obj M)
          (U := V) ((show Γ(Z, i ⁻¹ᵁ V) from a) • (show Γ(M, i ⁻¹ᵁ V) from t))) =
      (show Γ(W, j ⁻¹ᵁ p ⁻¹ᵁ V) from (scalars h).app (p ⁻¹ᵁ V) (pullbackLocalSection p a)) •
        (show Γ((Modules.pullback q).obj M, j ⁻¹ᵁ p ⁻¹ᵁ V) from
          ((baseChangeNatTrans h).app M).app (p ⁻¹ᵁ V) (pullbackLocalSection p t)) := by
  let e : j ⁻¹ᵁ p ⁻¹ᵁ V = q ⁻¹ᵁ i ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h]
  have transport (N : Z.Modules) (z : Γ((Modules.pushforward i).obj N, V)) :
      ((baseChangeNatTrans h).app N).app (p ⁻¹ᵁ V) (pullbackLocalSection p z) =
        ((Modules.pullback q).obj N).presheaf.map (eqToHom e).op
          (pullbackLocalSection q (show Γ(N, i ⁻¹ᵁ V) from z)) :=
    ConcreteCategory.congr_hom (unit_app_app_comp_baseChangeHom_app i p j q h N V) z
  have unit : (scalars h).app (p ⁻¹ᵁ V) (pullbackLocalSection p a) =
      (𝟙_ W.Modules).presheaf.map (eqToHom e).op
        (show Γ(𝟙_ W.Modules, q ⁻¹ᵁ i ⁻¹ᵁ V) from q.app _ (show Γ(Z, i ⁻¹ᵁ V) from a)) := by
    change (pullbackTensorUnitObjIso q).hom.app (j ⁻¹ᵁ p ⁻¹ᵁ V)
      (((baseChangeNatTrans h).app _).app _ (pullbackLocalSection p a)) = _
    erw [transport _ a, Hom.app_presheaf_map,
      pullbackTensorUnitObjIso_hom_app_pullbackLocalSection']
  erw [transport M, unit, transport M t, pullbackLocalSection_smul, Modules.map_smul]
  rfl

private theorem generator (F : X.Modules) {V : X.Opens} (s : Γ(F, V)) :
    ((baseChangeNatTrans h).app ((Modules.pullback i).obj F)).app (p ⁻¹ᵁ V)
      (pullbackLocalSection p (U := V)
        (L := (Modules.pushforward i).obj ((Modules.pullback i).obj F))
        (pullbackLocalSection i s)) =
      ((pullbackTwoSquare h).app F).app (j ⁻¹ᵁ p ⁻¹ᵁ V)
        (pullbackLocalSection j (pullbackLocalSection p s)) := by
  have eq := congrArg (fun k => Modules.Hom.app k (p ⁻¹ᵁ V) (pullbackLocalSection p s))
    (unit_baseChangeHom h F)
  rw [Hom.comp_app, CategoryTheory.comp_apply, ← pullbackLocalSection_app] at eq
  exact eq

private theorem square (F : X.Modules) :
    (Modules.pullback p).map (projectionMorphism i F) ≫
        (baseChangeNatTrans h).app ((Modules.pullback i).obj F) =
      (pullbackTensorObjIso p _ F).hom ≫ (scalars h ▷ (Modules.pullback p).obj F) ≫
        projectionMorphism j ((Modules.pullback p).obj F) ≫
          (Modules.pushforward j).map ((pullbackTwoSquare h).app F) := by
  apply ((pullbackPushforwardAdjunction p).homEquiv _ _).injective
  apply tensor_hom_ext
  intro V a s
  rw [← app_pullbackLocalSection, ← app_pullbackLocalSection]
  simp only [Hom.comp_app, CategoryTheory.comp_apply]
  rw [← pullbackLocalSection_app, action, pullbackTensorObjIso_hom_app_pullbackLocalSection,
    whiskerRight_app_tensorSections, action]
  erw [intertwine h ((Modules.pullback i).obj F) V a
    (show Γ((Modules.pushforward i).obj ((Modules.pullback i).obj F), V) from
      pullbackLocalSection i s), generator h F s]
  exact (Hom.app_smul ((pullbackTwoSquare h).app F) (U := j ⁻¹ᵁ p ⁻¹ᵁ V)
    (show Γ(W, j ⁻¹ᵁ p ⁻¹ᵁ V) from (scalars h).app _ (pullbackLocalSection p a))
    (pullbackLocalSection j (pullbackLocalSection p s))).symm

theorem criterion (F : X.Modules) (bc : ∀ M : Z.Modules, IsIso ((baseChangeNatTrans h).app M)) :
    IsIso ((Modules.pullback p).map (projectionMorphism i F)) ↔
      IsIso (projectionMorphism j ((Modules.pullback p).obj F)) := by
  have : IsIso ((baseChangeNatTrans h).app (𝟙_ Z.Modules)) := bc _
  have : IsIso ((baseChangeNatTrans h).app ((Modules.pullback i).obj F)) := bc _
  have : IsIso (scalars h) := by
    unfold scalars
    infer_instance
  rw [← isIso_comp_right_iff _ ((baseChangeNatTrans h).app ((Modules.pullback i).obj F)),
    square h F, isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]

end ProjectionBaseChange

theorem isIso_pullback_map_projectionMorphism_iff {Z X : Scheme.{u}} (i : Z ⟶ X)
    (F : X.Modules) (U : X.Opens) :
    IsIso ((Modules.pullback U.ι).map (projectionMorphism i F)) ↔
      IsIso (projectionMorphism (i ∣_ U) ((Modules.pullback U.ι).obj F)) :=
  ProjectionBaseChange.criterion (morphismRestrict_ι i U).symm F
    (isIso_baseChangeHom_of_isOpenImmersion (isPullback_morphismRestrict i U).flip)

end AlgebraicGeometry.Scheme.Modules

attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp]
  AlgebraicGeometry.Scheme.Modules.tensorPow_zero
  AlgebraicGeometry.Scheme.Modules.tensorPow_succ
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right
  AlgebraicGeometry.Scheme.Modules.map_unitSection
  AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply
  AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add
  PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom
  SheafOfModules.ihomSectionsEquivFamily_unit
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply
  SheafOfModules.ihomEval_unit_app
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left
  AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply
  SheafOfModules.unit_ihomSectionsEquivFamily
  AlgebraicGeometry.Scheme.Modules.familyOfHom_app
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply
