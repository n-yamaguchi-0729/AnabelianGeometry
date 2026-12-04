/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.DivisorScalarExtensionClasses
public import Nyll.JacobianVarieties.Generalized.RigidifiedEulerZeroComparison
public import Nyll.JacobianVarieties.Generalized.ModulusCurveIdeal
public import Nyll.JacobianVarieties.Generalized.ModulusAbelGroupScalarExtension

/-! # Scalar extension on ground-field rigidified classes and points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra
open AlgebraicGeometry.RelPicard AlgebraicGeometry.RelPicard.BaseChange
open AlgebraicGeometry.SmoothProperCurve
open scoped CategoryTheory.MonObj

attribute [local instance] filteredCommGrpHasColimitsOfShape

namespace AlgebraicGeometry.GeneralizedJacobian

open RigidifiedLineBundle

private theorem classesPullback_congr_of_mono {X X' A A' : Scheme.{u}}
    {i : A ⟶ X} [Mono i] {i' : A' ⟶ X'} {f f' : X' ⟶ X} {g g' : A' ⟶ A}
    (h : f = f') (w : i' ≫ f = g ≫ i) (w' : i' ≫ f' = g' ≫ i)
    (z : Classes i) : classesPullback f g w z = classesPullback f' g' w' z := by
  apply classesPullback_congr h _ w w' z
  exact (cancel_mono i).mp (w.symm.trans ((congrArg (i' ≫ ·) h).trans w'))

/-- The identity-test comparison is pullback along the original closed-modulus square. -/
theorem closedModulusIdentityClassesEquiv_apply
    {K : Type u} [Field K] {X A : Scheme.{u}} (c : X ⟶ Spec (.of K))
    (i : A ⟶ X) [IsClosedImmersion i] (z : Classes (i).ker.subschemeι) :
    closedModulusIdentityClassesEquiv c i z =
      classesPullback (pullback.fst c (𝟙 _)) (pullback.fst (i ≫ c) (𝟙 _) ≫ i.toImage)
        (by
          rw [modulusIdentityBaseChange_square, Category.assoc, Scheme.Hom.toImage_imageι]) z := by
  change classesPullback (pullback.fst c (𝟙 _)) (pullback.fst (i ≫ c) (𝟙 _)) _
    (classesPullback (𝟙 _) i.toImage _ z) = _
  rw [classesPullback_comp]
  exact classesPullback_congr (Category.comp_id _) rfl _ _ z

section Scalar

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of K))
    {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))

local notation "s" => specMap K L
local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity s
local notation "i" => modulusCurveMap D
local notation "iL" => modulusCurveMap DL

/-- The kernel ideal on the scalar-extended curve is the pullback of the
whole original modulus ideal. -/
theorem modulusCurveIdeal_changeBaseOfIdentity :
    modulusCurveIdeal DL = (modulusCurveIdeal D).comap (pullback.fst c s) := by
  let a := divisorScalarExtensionModulusIso D L
  let h := isPullback_modulusBaseChange c i s
  have he : iL = a.hom ≫ modulusBaseChange c i s :=
    divisorScalarExtensionModulusIso_square D L
  change (iL).ker = (i).ker.comap (pullback.fst c s)
  rw [he, Scheme.Hom.ker_comp_of_isIso, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

/-- The scalar comparison is pullback along the canonical test-scheme square. -/
theorem divisorScalarExtensionClassesEquiv_apply {T : Scheme.{u}}
    (t : T ⟶ Spec (.of L)) (z : Classes (modulusBaseChange cL iL t)) :
    let a := divisorScalarExtensionModulusIso D L
    let w := divisorScalarExtensionModulusIso_square D L
    let b := modulusIsoPullback cL a w t
    let e := κ c L t
    let a' := modulusScalarExtensionIso c i L t
    divisorScalarExtensionClassesEquiv c D L t z =
      classesPullback e.inv (a'.inv ≫ b.inv)
        (by
          have hb := inverse_square (Iso.refl _) b (modulusIsoPullback_square cL a w t)
          change modulusBaseChange cL (modulusBaseChange c i s) t ≫ 𝟙 _ = _ at hb
          rw [Category.comp_id] at hb
          exact (inverse_square e a' (modulusScalarExtension_square c i L t)).trans
            ((congrArg (a'.inv ≫ ·) hb).trans (Category.assoc _ _ _).symm)) z := by
  intro a w b e a'
  change classesPullback e.inv a'.inv _
    (classesPullback (𝟙 _) b.inv _ z) = _
  rw [classesPullback_comp]
  exact classesPullback_congr (Category.comp_id _) rfl _ _ z

/-- Restriction of identity-test rigidified classes to the larger field agrees
with the scalar extension of the original full modulus square. -/
theorem closedModulusIdentityClassesEquiv_divisorScalarExtension
    (g : (iL).ker.subscheme ⟶ (i).ker.subscheme)
    (w : (iL).ker.subschemeι ≫ pullback.fst c s = g ≫ (i).ker.subschemeι)
    (z : Classes (i).ker.subschemeι) :
    let t := 𝟙 (Spec (.of L))
    let a : Over.mk (t ≫ s) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
      Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    divisorScalarExtensionClassesEquiv c D L t
      (closedModulusIdentityClassesEquiv cL iL
        (classesPullback (pullback.fst c s) g w z)) =
      (modulusPicardPresheaf c i).map a.op (closedModulusIdentityClassesEquiv c i z) := by
  intro t a
  let a' : SchemeHomOver (t ≫ s) (𝟙 (Spec (.of K))) := ⟨a.left, Over.w a⟩
  rw [divisorScalarExtensionClassesEquiv_apply, closedModulusIdentityClassesEquiv_apply,
    classesPullback_comp, classesPullback_comp, closedModulusIdentityClassesEquiv_apply]
  change classesPullback _ _ _ z = classesPullback (baseChangeSnd c a')
    (baseChangeSnd (i ≫ c) a') _ (classesPullback _ _ _ z)
  rw [classesPullback_comp]
  apply classesPullback_congr_of_mono
  change ((κ c L t).inv ≫ pullback.fst cL t) ≫ pullback.fst c s =
    baseChangeSnd c a' ≫ pullback.fst c (𝟙 _)
  rw [Category.assoc, ← κ_hom_fst, Iso.inv_hom_id_assoc]
  simp only [baseChangeSnd, pullback.lift_fst, Category.comp_id]

variable [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

/-- Pulling a closed-modulus representative back and then classifying it gives
the genuine scalar extension of the original generalized Jacobian point. -/
theorem groupScalarExtensionPointEquiv_closedModulusClasses
    (g : (iL).ker.subscheme ⟶ (i).ker.subscheme)
    (w : (iL).ker.subschemeι ≫ pullback.fst c s = g ≫ (i).ker.subschemeι)
    (z : Classes (i).ker.subschemeι)
    (hz : closedModulusIdentityClassesEquiv c i z ∈
      modulusPicardZeroSubgroup c i (Over.mk (𝟙 (Spec (.of K)))))
    (hzL : closedModulusIdentityClassesEquiv cL iL
      (classesPullback (pullback.fst c s) g w z) ∈
        modulusPicardZeroSubgroup cL iL (Over.mk (𝟙 (Spec (.of L))))) :
    let T := Over.mk (𝟙 (Spec (.of L)))
    let S := Over.mk (𝟙 (Spec (.of K)))
    let W := (Over.map s).obj T
    let a : W ⟶ S := Over.homMk s ((Category.comp_id _).trans (Category.id_comp _).symm)
    let J := Scheme.fppfTopology.over (Spec (.of K))
    let Jₗ := Scheme.fppfTopology.over (Spec (.of L))
    let P := modulusPicardZeroGroupPresheaf c i
    let Pₗ := modulusPicardZeroGroupPresheaf cL iL
    let unitK := toSheafify J P
    let unitL := toSheafify Jₗ Pₗ
    let x : P.obj (op S) := ⟨closedModulusIdentityClassesEquiv c i z, hz⟩
    let y : Pₗ.obj (op T) :=
      ⟨closedModulusIdentityClassesEquiv cL iL
        (classesPullback (pullback.fst c s) g w z), hzL⟩
    groupScalarExtensionPointEquiv c D L T
      ((pointEquiv cL DL T).symm ((unitL.app (op T)).hom y)) =
      a ≫ (pointEquiv c D S).symm ((unitK.app (op S)).hom x) := by
  intro T S W a J Jₗ P Pₗ unitK unitL x y
  let Q := (modulusPicardZeroGroupSheaf c i).obj
  let τ : Pₗ.obj (op T) →* P.obj (op W) :=
    ((modulusPicardZeroGroup_divisorScalarExtensionIso D L).hom.app (op T)).hom
  let σ := ((modulusPicardZeroGroupSheaf_divisorScalarExtensionIso D L).hom.hom.app
    (op T)).hom
  have hraw : τ y = (P.map a.op).hom x := by
    apply Subtype.ext
    exact closedModulusIdentityClassesEquiv_divisorScalarExtension c D g w z
  have hunit : σ ((unitL.app (op T)).hom y) = (unitK.app (op W)).hom (τ y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSheafify_modulusPicardZeroGroup_divisorScalarExtension D L) (op T)) y
  have hnat : (unitK.app (op W)).hom ((P.map a.op).hom x) =
      (Q.map a.op).hom ((unitK.app (op S)).hom x) :=
    ConcreteCategory.congr_hom (unitK.naturality a.op) x
  have hpt {U : Over (Spec (.of K))} (p : U ⟶ (groupScheme c D).X) :
      pointEquiv c D U p = (groupRepresentable c D).homEquiv p := by
    cases d <;> rfl
  have hp := (groupRepresentable c D).homEquiv_comp a
    ((pointEquiv c D S).symm ((unitK.app (op S)).hom x))
  simp only [← hpt] at hp
  apply (pointEquiv c D W).injective
  change pointEquiv c D W ((pointEquiv c D W).symm
    (σ (pointEquiv cL DL T ((pointEquiv cL DL T).symm ((unitL.app (op T)).hom y))))) = _
  have hK := (pointEquiv c D S).apply_symm_apply ((unitK.app (op S)).hom x)
  have hL := (pointEquiv cL DL T).apply_symm_apply ((unitL.app (op T)).hom y)
  have hright := hp.trans (congrArg (Q.map a.op).hom hK)
  exact ((pointEquiv c D W).apply_symm_apply _).trans
    ((congrArg σ hL).trans
      (hunit.trans ((congrArg ((unitK.app (op W)).hom) hraw).trans (hnat.trans hright.symm))))

end Scalar

end AlgebraicGeometry.GeneralizedJacobian
