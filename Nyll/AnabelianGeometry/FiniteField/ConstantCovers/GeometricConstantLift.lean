/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediateInclusion

/-! # The geometric lift to a constant cover -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace AlgebraicGeometry.FiniteEtale

section OriginalGeometricConstantLift

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The fixed original geometric chart projects to each actual finite
constant cover by the original inclusion of its coefficient field. -/
noncomputable def originalGeometricConstantCoverLift :
    Limits.pullback (Spec.algebraMap k κ) f ⟶
      ((pullback f).obj (originalConstantFieldCover k E)).left :=
  Limits.pullback.lift
    (Limits.pullback.fst (Spec.algebraMap k κ) f ≫ Spec.algebraMap E κ)
    (Limits.pullback.snd (Spec.algebraMap k κ) f) (by
      change (Limits.pullback.fst (Spec.algebraMap k κ) f ≫ Spec.algebraMap E κ) ≫
        Spec.algebraMap k E = Limits.pullback.snd (Spec.algebraMap k κ) f ≫ f
      rw [Category.assoc, Scheme.spec_algebraMap_tower k E κ]
      exact Limits.pullback.condition)

/-- This map keeps the literal projection to the original scheme. -/
@[reassoc]
theorem originalGeometricConstantCoverLift_projection :
    originalGeometricConstantCoverLift k κ E f ≫
        ((pullback f).obj (originalConstantFieldCover k E)).hom =
      Limits.pullback.snd (Spec.algebraMap k κ) f :=
  Limits.pullback.lift_snd _ _ _

private theorem originalGeometricConstantCoverLift_snd :
    originalGeometricConstantCoverLift k κ E f ≫
        Limits.pullback.snd (originalConstantFieldCover k E).hom f =
      Limits.pullback.snd (Spec.algebraMap k κ) f :=
  originalGeometricConstantCoverLift_projection k κ E f

/-- This map keeps the literal inclusion of the original finite constants. -/
@[reassoc]
theorem originalGeometricConstantCoverLift_coefficient :
    originalGeometricConstantCoverLift k κ E f ≫
        Limits.pullback.fst (originalConstantFieldCover k E).hom f =
      Limits.pullback.fst (Spec.algebraMap k κ) f ≫ Spec.algebraMap E κ :=
  Limits.pullback.lift_fst _ _ _

/-- The fixed geometric chart is an actual constant pullback at every stage. -/
theorem originalGeometricConstantCoverLift_isPullback :
    IsPullback (originalGeometricConstantCoverLift k κ E f)
      (Limits.pullback.fst (Spec.algebraMap k κ) f)
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (Spec.algebraMap E κ) := by
  apply IsPullback.flip
  refine IsPullback.of_bot ?_
    (originalGeometricConstantCoverLift_coefficient k κ E f).symm
    (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom f)
  have hπ : originalGeometricConstantCoverLift k κ E f ≫
      Limits.pullback.snd (originalConstantFieldCover k E).hom f =
        Limits.pullback.snd (Spec.algebraMap k κ) f :=
    originalGeometricConstantCoverLift_projection k κ E f
  have hβ : Spec.algebraMap E κ ≫ (originalConstantFieldCover k E).hom =
      Spec.algebraMap k κ := Scheme.spec_algebraMap_tower k E κ
  exact (congrArg₂
    (fun (q : Limits.pullback (Spec.algebraMap k κ) f ⟶ X)
      (g : Spec (.of κ) ⟶ Spec (.of k)) =>
      IsPullback (Limits.pullback.fst (Spec.algebraMap k κ) f) q g f)
    hπ hβ).mpr (IsPullback.of_hasPullback (Spec.algebraMap k κ) f)

/-- Every stage point lies under the fixed original geometric chart. -/
theorem originalGeometricConstantCoverLift_surjective :
    Surjective (originalGeometricConstantCoverLift k κ E f) := by
  have hsurj : Surjective (Spec.algebraMap E κ) :=
    ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  exact MorphismProperty.of_isPullback (P := @Surjective)
    (originalGeometricConstantCoverLift_isPullback k κ E f).flip hsurj

/-- Projection from the fixed geometric chart commutes with each original
inclusion in the finite constant tower. -/
theorem originalGeometricConstantCoverLift_inclusion
    (F : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))] (hEF : E ≤ F) :
    originalGeometricConstantCoverLift k κ F f ≫
        constantIntermediatePullbackMap k κ E F hEF f =
      originalGeometricConstantCoverLift k κ E f := by
  have hconstant : Spec.algebraMap F κ ≫
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom) =
        Spec.algebraMap E κ := by
    rw [← Spec.map_comp]
    rfl
  let Yκ : Scheme.{u} := Limits.pullback (Spec.algebraMap k κ) f
  let YF : Scheme.{u} := Limits.pullback (originalConstantFieldCover k F).hom f
  let YE : Scheme.{u} := Limits.pullback (originalConstantFieldCover k E).hom f
  let L_F : Yκ ⟶ YF := originalGeometricConstantCoverLift k κ F f
  let L_E : Yκ ⟶ YE := originalGeometricConstantCoverLift k κ E f
  let I : YF ⟶ YE := constantIntermediatePullbackMap k κ E F hEF f
  let aE : YE ⟶ Spec (.of E) := Limits.pullback.fst (originalConstantFieldCover k E).hom f
  let aF : YF ⟶ Spec (.of F) := Limits.pullback.fst (originalConstantFieldCover k F).hom f
  let aκ : Yκ ⟶ Spec (.of κ) := Limits.pullback.fst (Spec.algebraMap k κ) f
  let bE : YE ⟶ X := Limits.pullback.snd (originalConstantFieldCover k E).hom f
  let bF : YF ⟶ X := Limits.pullback.snd (originalConstantFieldCover k F).hom f
  let bκ : Yκ ⟶ X := Limits.pullback.snd (Spec.algebraMap k κ) f
  let e : Spec (.of F) ⟶ Spec (.of E) :=
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hEF).toRingHom)
  have hIa : I ≫ aE = aF ≫ e :=
    constantIntermediatePullbackMap_fst k κ E F hEF f
  have hIb : I ≫ bE = bF := constantIntermediatePullbackMap_snd k κ E F hEF f
  have hFa : L_F ≫ aF = aκ ≫ Spec.algebraMap F κ :=
    originalGeometricConstantCoverLift_coefficient k κ F f
  have hEa : L_E ≫ aE = aκ ≫ Spec.algebraMap E κ :=
    originalGeometricConstantCoverLift_coefficient k κ E f
  have hFb : L_F ≫ bF = bκ := originalGeometricConstantCoverLift_snd k κ F f
  have hEb : L_E ≫ bE = bκ := originalGeometricConstantCoverLift_snd k κ E f
  change L_F ≫ I = L_E
  apply Limits.pullback.hom_ext
  · change (L_F ≫ I) ≫ aE = L_E ≫ aE
    calc
      _ = L_F ≫ (I ≫ aE) := Category.assoc _ _ _
      _ = L_F ≫ (aF ≫ e) := congrArg (fun q : YF ⟶ Spec (.of E) => L_F ≫ q) hIa
      _ = (L_F ≫ aF) ≫ e := (Category.assoc _ _ _).symm
      _ = (aκ ≫ Spec.algebraMap F κ) ≫ e := congrArg (fun q => q ≫ e) hFa
      _ = aκ ≫ (Spec.algebraMap F κ ≫ e) := Category.assoc _ _ _
      _ = aκ ≫ Spec.algebraMap E κ := congrArg (fun q => aκ ≫ q) hconstant
      _ = _ := hEa.symm
  · change (L_F ≫ I) ≫ bE = L_E ≫ bE
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun q : YF ⟶ X => L_F ≫ q) hIb).trans (hFb.trans hEb.symm))

/-- The literal geometric projection commutes with the actual coefficient
actions at the geometric and native finite stages. -/
theorem originalGeometricConstantCoverLift_coefficientAction
    [_root_.Normal k E] (γ : Gal(κ/k)) :
    (coefficientBaseChangeIso k κ f γ).hom ≫
        originalGeometricConstantCoverLift k κ E f =
      originalGeometricConstantCoverLift k κ E f ≫
        (coefficientBaseChangeIso k E f (γ.restrictNormal E)).hom := by
  have hcoeff : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ Spec.algebraMap E κ =
      Spec.algebraMap E κ ≫ Spec.map (CommRingCat.ofHom
        (γ.restrictNormal E).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg (fun r : E →+* κ => Spec.map (CommRingCat.ofHom r))
    exact RingHom.ext fun a => (AlgEquiv.restrictNormal_commutes γ E a).symm
  let Yκ : Scheme.{u} := Limits.pullback (Spec.algebraMap k κ) f
  let YE : Scheme.{u} := Limits.pullback (originalConstantFieldCover k E).hom f
  let aE : YE ⟶ Spec (.of E) := Limits.pullback.fst (originalConstantFieldCover k E).hom f
  let aκ : Yκ ⟶ Spec (.of κ) := Limits.pullback.fst (Spec.algebraMap k κ) f
  let bE : YE ⟶ X := Limits.pullback.snd (originalConstantFieldCover k E).hom f
  let bκ : Yκ ⟶ X := Limits.pullback.snd (Spec.algebraMap k κ) f
  let L : Yκ ⟶ YE := originalGeometricConstantCoverLift k κ E f
  let θκ : Yκ ⟶ Yκ := (coefficientBaseChangeIso k κ f γ).hom
  let θE : YE ⟶ YE := (coefficientBaseChangeIso k E f (γ.restrictNormal E)).hom
  let rκ : Spec (.of κ) ⟶ Spec (.of κ) := Spec.map (CommRingCat.ofHom γ.toRingHom)
  let rE : Spec (.of E) ⟶ Spec (.of E) :=
    Spec.map (CommRingCat.ofHom (γ.restrictNormal E).toRingHom)
  have hLa : L ≫ aE = aκ ≫ Spec.algebraMap E κ :=
    originalGeometricConstantCoverLift_coefficient k κ E f
  have hLb : L ≫ bE = bκ := originalGeometricConstantCoverLift_snd k κ E f
  have hκa : θκ ≫ aκ = aκ ≫ rκ := coefficientBaseChangeIso_hom_fst k κ f γ
  have hκb : θκ ≫ bκ = bκ := coefficientBaseChangeIso_hom_snd k κ f γ
  have hEa : θE ≫ aE = aE ≫ rE :=
    coefficientBaseChangeIso_hom_fst k E f (γ.restrictNormal E)
  have hEb : θE ≫ bE = bE := coefficientBaseChangeIso_hom_snd k E f (γ.restrictNormal E)
  change θκ ≫ L = L ≫ θE
  apply Limits.pullback.hom_ext
  · change (θκ ≫ L) ≫ aE = (L ≫ θE) ≫ aE
    calc
      _ = (θκ ≫ aκ) ≫ Spec.algebraMap E κ :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun q => θκ ≫ q) hLa).trans (Category.assoc _ _ _).symm)
      _ = aκ ≫ (rκ ≫ Spec.algebraMap E κ) :=
        (congrArg (fun q => q ≫ Spec.algebraMap E κ) hκa).trans (Category.assoc _ _ _)
      _ = aκ ≫ (Spec.algebraMap E κ ≫ rE) := congrArg (fun q => aκ ≫ q) hcoeff
      _ = (L ≫ aE) ≫ rE :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun q => q ≫ rE) hLa.symm)
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (fun q => L ≫ q) hEa.symm).trans (Category.assoc _ _ _).symm)
  · change (θκ ≫ L) ≫ bE = (L ≫ θE) ≫ bE
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun q => θκ ≫ q) hLb).trans
        (hκb.trans (hLb.symm.trans
          ((congrArg (fun q => L ≫ q) hEb.symm).trans (Category.assoc _ _ _).symm))))

end OriginalGeometricConstantLift

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Tame

universe u

open AnabelianGeometry.WeightFiltration

/-- Alignment identifies the fixed original geometric point with the
original selected point at every native finite constant stage. -/
theorem TameGenericMarking.originalGeometricConstantCoverLift_point
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ] (E : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
    [IsIntegral (Limits.pullback (Spec.algebraMap k κ) f : Scheme.{u})]
    (M : TameGenericMarking k κ f) :
    let Ω := SeparableClosure X.functionField
    let Y := (Limits.pullback (Spec.algebraMap k κ) f : Scheme.{u})
    let _ : Algebra Y.functionField Ω := M.fieldAlgebra
    Y.genericExtensionMorphism Ω ≫ originalGeometricConstantCoverLift k κ E f =
      arithmeticConstantFieldLift k E κ f (X.genericExtensionMorphism Ω) := by
  intro Ω Y fieldAlgebra
  have : IsSepClosed Ω := IsSepClosure.sep_closed X.functionField
  let : Algebra k Ω := M.baseAlgebra
  let : Algebra κ Ω := M.geometricAlgebra
  have : IsScalarTower k κ Ω := M.coefficientTower
  let YE : Scheme.{u} := Limits.pullback (originalConstantFieldCover k E).hom f
  let aE : YE ⟶ Spec (.of E) := Limits.pullback.fst (originalConstantFieldCover k E).hom f
  let aκ : Y ⟶ Spec (.of κ) := Limits.pullback.fst (Spec.algebraMap k κ) f
  let bE : YE ⟶ X := Limits.pullback.snd (originalConstantFieldCover k E).hom f
  let bκ : Y ⟶ X := Limits.pullback.snd (Spec.algebraMap k κ) f
  let xκ : Spec (.of Ω) ⟶ Y := Y.genericExtensionMorphism Ω
  let x : Spec (.of Ω) ⟶ X := X.genericExtensionMorphism Ω
  let xE : Spec (.of Ω) ⟶ YE := arithmeticConstantFieldLift k E κ f x
  let L : Y ⟶ YE := originalGeometricConstantCoverLift k κ E f
  have hLa : L ≫ aE = aκ ≫ Spec.algebraMap E κ :=
    originalGeometricConstantCoverLift_coefficient k κ E f
  have hLb : L ≫ bE = bκ := originalGeometricConstantCoverLift_snd k κ E f
  have hκa : xκ ≫ aκ = ξ κ Ω := M.overCoefficient
  have hκb : xκ ≫ bκ = x := M.overOriginal
  have hEa : xE ≫ aE = ξ κ Ω ≫ Spec.algebraMap E κ :=
    arithmeticConstantFieldLift_coefficient_eq_of_alignedComparison
      k E κ Ω f x M.overBase M.aligned
  have hEb : xE ≫ bE = x := arithmeticConstantFieldLift_comp k E κ f x
  change xκ ≫ L = xE
  apply Limits.pullback.hom_ext
  · change (xκ ≫ L) ≫ aE = xE ≫ aE
    calc
      _ = xκ ≫ (L ≫ aE) := Category.assoc _ _ _
      _ = xκ ≫ (aκ ≫ Spec.algebraMap E κ) := congrArg (fun q => xκ ≫ q) hLa
      _ = (xκ ≫ aκ) ≫ Spec.algebraMap E κ := (Category.assoc _ _ _).symm
      _ = ξ κ Ω ≫ Spec.algebraMap E κ := congrArg (fun q => q ≫ Spec.algebraMap E κ) hκa
      _ = _ := hEa.symm
  · change (xκ ≫ L) ≫ bE = xE ≫ bE
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun q => xκ ≫ q) hLb).trans (hκb.trans hEb.symm))

end EtaleFundamentalGroups.Tame
