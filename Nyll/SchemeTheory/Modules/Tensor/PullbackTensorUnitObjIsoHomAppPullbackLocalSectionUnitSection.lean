/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorObjIsoHomAppPullbackLocalSection
public import Mathlib.Util.WithWeakNamespace
import Nyll.SchemeTheory.Modules.Frames.PullbackFrame

/-! # Unit section under pullback

Evaluate the left unit coherence diagram on a pair of ones. Its lower edge
acts by a scalar on the pulled-back generator. Faithfulness of this action
determines the scalar without computing any sheafification maps.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules.PullbackTensorSections

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private lemma faithful (V : Y.Opens) :
    Function.Injective fun a : Γ(X, f ⁻¹ᵁ V) => a • pullbackLocalSection f (unitSection V) := by
  have res := map_homOfLE_pullbackLocalSection f (le_top : V ≤ ⊤)
    (unitSection (⊤ : Y.Opens))
  rw [map_unitSection] at res
  rw [← res]
  exact (bijective_smul_unit_app_of_bijective_smul f (𝟙_ Y.Modules)
    (unitSection ⊤) (V := ⊤) (fun W h => isFrameOn_unitSection (X := Y) (U := ⊤) ⊤ h h)
    (f ⁻¹ᵁ V) (f.preimage_mono le_top)).1

private lemma oneActs {Z : Scheme.{u}} {U : Z.Opens} {M : Z.Modules} (t : Γ(M, U)) :
    (λ_ M).hom.app U (tensorSections (unitSection U) t) = t :=
  (leftUnitor_hom_app_tensorSections (1 : Γ(Z, U)) t).trans (one_smul _ _)

theorem pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection (V : Y.Opens) :
    (pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V) (pullbackLocalSection f (Modules.unitSection V))
      = Modules.unitSection (f ⁻¹ᵁ V) := by
  let L := (Modules.pullback f).obj (𝟙_ Y.Modules)
  let t := pullbackLocalSection f (unitSection V)
  have coherence :
      (pullbackTensorObjIso f (𝟙_ Y.Modules) (𝟙_ Y.Modules)).hom ≫
          (pullbackTensorUnitObjIso f).hom ▷ L ≫ (λ_ L).hom =
        (Modules.pullback f).map (λ_ (𝟙_ Y.Modules)).hom :=
    Functor.OplaxMonoidal.left_unitality_hom (Modules.pullback f) _
  have eq := congrArg (fun k => Scheme.Modules.Hom.app k (f ⁻¹ᵁ V)
    (pullbackLocalSection f (tensorSections (unitSection V) (unitSection V)))) coherence
  rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    pullbackTensorObjIso_hom_app_pullbackLocalSection, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply, whiskerRight_app_tensorSections,
    ← pullbackLocalSection_app, oneActs] at eq
  let a : Γ(X, f ⁻¹ᵁ V) := (pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V) t
  change a = 1
  apply faithful f V
  exact (leftUnitor_hom_app_tensorSections a t).symm.trans
    (eq.trans (one_smul Γ(X, f ⁻¹ᵁ V) t).symm)

theorem pullbackTensorUnitObjIso_hom_app_pullbackLocalSection' (V : Y.Opens) (g : Γ(𝟙_
    Y.Modules, V)) :
    ((pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V)) (pullbackLocalSection f g) =
      (show Γ(𝟙_ X.Modules, f ⁻¹ᵁ V) from f.app V (show Γ(Y, V) from g)) := by
  let a : Γ(Y, V) := g
  calc
    _ = (pullbackTensorUnitObjIso f).hom.app (f ⁻¹ᵁ V)
        (pullbackLocalSection f (a • unitSection V)) := by rw [smul_unitSection]
    _ = _ := by
      rw [pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul,
        pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection]
      exact smul_unitSection (f.app V a)

end AlgebraicGeometry.Scheme.Modules.PullbackTensorSections

end

with_weak_namespace AlgebraicGeometry.Scheme
open Modules in
with_weak_namespace _root_.AlgebraicGeometry.Scheme.Modules
theorem pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
    {X Y : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y) (U : Y.Opens) :
    (AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso φ).hom.app (φ ⁻¹ᵁ U)
      (AlgebraicGeometry.Scheme.Modules.pullbackLocalSection φ
        (AlgebraicGeometry.Scheme.Modules.unitSection U)) =
    AlgebraicGeometry.Scheme.Modules.unitSection (φ ⁻¹ᵁ U) :=
  PullbackTensorSections.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection φ U
end Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
end AlgebraicCurves.Geometry.Sheaves.Proofs
end ProofImplementation
