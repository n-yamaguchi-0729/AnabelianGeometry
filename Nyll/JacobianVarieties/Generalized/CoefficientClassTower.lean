/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.CurveModulusIso
public import Nyll.JacobianVarieties.Generalized.RawClassPointScalarExtension

/-! # Rigidified classes along a tower of coefficient fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra
open AlgebraicGeometry.RelPicard AlgebraicGeometry.RelPicard.BaseChange
open AlgebraicGeometry.SmoothProperCurve
open scoped CategoryTheory.MonObj

attribute [local instance] filteredCommGrpHasColimitsOfShape


namespace AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

/-- The latter class is pullback along the curve morphism and the induced map of moduli. -/
def IsPulledBack {X Y A B : Scheme.{u}} {i : A ⟶ X} {j : B ⟶ Y} (f : Y ⟶ X)
    (x : Classes i) (y : Classes j) : Prop :=
  ∃ g : B ⟶ A, ∃ w : j ≫ f = g ≫ i, classesPullback f g w x = y

/-- Successive pullbacks compose along the original curve morphisms. -/
theorem IsPulledBack.comp {X Y Z A B C : Scheme.{u}} {i : A ⟶ X} {j : B ⟶ Y} {k : C ⟶ Z}
    {f : Y ⟶ X} {g : Z ⟶ Y} {x : Classes i} {y : Classes j} {z : Classes k}
    (h : IsPulledBack f x y) (h' : IsPulledBack g y z) : IsPulledBack (g ≫ f) x z := by
  obtain ⟨u, hu, hx⟩ := h
  obtain ⟨v, hv, hy⟩ := h'
  refine ⟨v ≫ u, ?_, ?_⟩
  · rw [← Category.assoc, hv, Category.assoc, hu, Category.assoc]
  · rw [← classesPullback_comp f u hu g v hv x, hx, hy]

/-- A closed modulus makes the class pullback depend only on the curve morphism. -/
theorem IsPulledBack.eq {X Y A B : Scheme.{u}} {i : A ⟶ X} [Mono i] {j : B ⟶ Y}
    {f : Y ⟶ X} {x : Classes i} {y z : Classes j}
    (h : IsPulledBack f x y) (h' : IsPulledBack f x z) : y = z := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact classesPullback_congr rfl ((cancel_mono i).mp (hu.symm.trans hv)) hu hv x

end AlgebraicGeometry.GeneralizedJacobian.RigidifiedLineBundle

namespace AlgebraicGeometry.GeneralizedJacobian

open RigidifiedLineBundle

section ChangeTest

variable {K : Type u} [Field K] {X A : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (i : A ⟶ X)

/-- Restriction on the class presheaf pulls back the actual modulus diagram. -/
theorem modulusPicardGroupPresheaf_map_pullback {T T' : Over (Spec (.of K))}
    (a : T' ⟶ T) (z : Classes (modulusBaseChange c i T.hom)) :
    let f : SchemeHomOver T'.hom T.hom := ⟨a.left, Over.w a⟩
    IsPulledBack (baseChangeSnd c f) z (((modulusPicardGroupPresheaf c i).map a.op).hom z) :=
  ⟨_, modulusBaseChange_naturality c i _, rfl⟩

end ChangeTest

section ScalarCurveIso

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (c' : Y ⟶ Spec (.of L))
  {d d' : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (D' : RelEffCartierDiv c' d' (𝟙 (Spec (.of L))))

local notation "s" => specMap K L
local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity s
local notation "i" => modulusCurveMap D
local notation "iL" => modulusCurveMap DL
local notation "i'" => modulusCurveMap D'

variable (e : Y ≅ Limits.pullback c (specMap K L))
  (he : e.hom ≫ baseChange K c L = c')
  (b : D'.I.subscheme ≅ (D.changeBaseOfIdentity (specMap K L)).I.subscheme)
  (w : modulusCurveMap D' ≫ e.hom =
    b.hom ≫ modulusCurveMap (D.changeBaseOfIdentity (specMap K L)))

/-- The forward scalar comparison is pullback along the inverse curve comparison. -/
theorem divisorScalarExtensionClassesEquiv_isPulledBack
    {T : Scheme.{u}} (t : T ⟶ Spec (.of L)) (z : Classes (modulusBaseChange cL iL t)) :
    IsPulledBack (κ c L t).inv z (divisorScalarExtensionClassesEquiv c D L t z) := by
  rw [divisorScalarExtensionClassesEquiv_apply]
  exact ⟨_, _, rfl⟩

/-- The inverse scalar comparison pulls back along the forward curve comparison. -/
theorem divisorScalarExtensionClassesEquiv_symm_isPulledBack
    {T : Scheme.{u}} (t : T ⟶ Spec (.of L))
    (z : Classes (modulusBaseChange c i (t ≫ s))) :
    IsPulledBack (κ c L t).hom z ((divisorScalarExtensionClassesEquiv c D L t).symm z) := by
  let a := divisorScalarExtensionModulusIso D L
  let w := divisorScalarExtensionModulusIso_square D L
  let q := modulusIsoPullback cL a w t
  let r := modulusScalarExtensionIso c i L t
  let g := q.hom ≫ r.hom
  have wg : modulusBaseChange cL iL t ≫ (κ c L t).hom =
      g ≫ modulusBaseChange c i (t ≫ s) := by
    calc
      _ = (q.hom ≫ modulusBaseChange cL (modulusBaseChange c i s) t) ≫ (κ c L t).hom :=
        congrArg (· ≫ (κ c L t).hom)
          ((modulusIsoPullback_square cL a w t).symm.trans (Category.comp_id _)).symm
      _ = q.hom ≫ (r.hom ≫ modulusBaseChange c i (t ≫ s)) :=
        (Category.assoc _ _ _).trans (congrArg (q.hom ≫ ·) (modulusScalarExtension_square c i L t))
      _ = _ := (Category.assoc _ _ _).symm
  let z' := classesPullback (κ c L t).hom g wg z
  refine ⟨g, wg, ?_⟩
  change z' = (divisorScalarExtensionClassesEquiv c D L t).symm z
  apply (divisorScalarExtensionClassesEquiv c D L t).injective
  rw [MulEquiv.apply_symm_apply]
  have hu : IsPulledBack (κ c L t).hom z z' := ⟨g, wg, rfl⟩
  have h := hu.comp (divisorScalarExtensionClassesEquiv_isPulledBack c D t z')
  rw [(κ c L t).inv_hom_id] at h
  exact h.eq ⟨𝟙 _, by rw [Category.comp_id, Category.id_comp], classesPullback_id z⟩

/-- The forward curve comparison pulls back the specified class. -/
theorem modulusCurveIsoClassesEquiv_isPulledBack
    {T : Scheme.{u}} (t : T ⟶ Spec (.of L)) (z : Classes (modulusBaseChange cL iL t)) :
    IsPulledBack (pullbackCurveIso e he t).hom z
      (modulusCurveIsoClassesEquiv e he b w t z) :=
  ⟨_, modulusCurveIso_square e he b w t, rfl⟩

/-- The inverse curve comparison pulls back along the inverse isomorphism. -/
theorem modulusCurveIsoClassesEquiv_symm_isPulledBack
    {T : Scheme.{u}} (t : T ⟶ Spec (.of L)) (z : Classes (modulusBaseChange c' i' t)) :
    IsPulledBack (pullbackCurveIso e he t).inv z
      ((modulusCurveIsoClassesEquiv e he b w t).symm z) :=
  ⟨_, inverse_square _ _ (modulusCurveIso_square e he b w t), rfl⟩

end ScalarCurveIso

section Projections

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (c' : Y ⟶ Spec (.of L))

local notation "s" => specMap K L
local notation "cL" => baseChange K c L
local notation "t" => 𝟙 (Spec (CommRingCat.of L))
local notation "tk" => 𝟙 (Spec (CommRingCat.of K))

variable (e : Y ≅ Limits.pullback c (specMap K L))
  (he : e.hom ≫ baseChange K c L = c')

private theorem pullbackCurveIso_inv_fst_id :
    (pullbackCurveIso e he t).inv ≫ pullback.fst c' t = pullback.fst cL t ≫ e.inv :=
  pullback.lift_fst _ _ _

/-- Viewing the identity test over the extension as the coefficient test
over the ground field gives the original curve projection. -/
theorem scalarCurveIso_compareProjection :
    let ident : SchemeHomOver s (t ≫ s) := ⟨𝟙 _, by rw [Category.id_comp, Category.id_comp]⟩
    baseChangeSnd c ident ≫ (κ c L t).inv ≫ (pullbackCurveIso e he t).inv =
      e.inv ≫ inv (pullback.fst c' t) := by
  intro ident
  have hproj : baseChangeSnd c ident ≫ (κ c L t).inv ≫ pullback.fst cL t = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ← κ_hom_fst, Iso.inv_hom_id_assoc,
        baseChangeSnd_fst', Category.id_comp]
    · rw [Category.assoc, Category.assoc, pullback.condition, ← κ_hom_snd]
      simp only [Iso.inv_hom_id_assoc, baseChangeSnd_snd',
        Category.id_comp, ident, Category.comp_id]
  apply (cancel_mono (pullback.fst c' t)).mp
  simp only [Category.assoc, pullbackCurveIso_inv_fst_id, IsIso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (κ c L t).inv, ← Category.assoc (baseChangeSnd c ident), hproj,
    Category.id_comp]

/-- On identity tests, the scalar change from a native compactification
projects to the old curve through the original tower morphism. -/
theorem scalarCurveIso_restrictProjection :
    let a : SchemeHomOver (t ≫ s) tk := ⟨s, by rw [Category.comp_id, Category.id_comp]⟩
    (pullbackCurveIso e he t).hom ≫ (κ c L t).hom ≫ baseChangeSnd c a =
      pullback.fst c' t ≫ e.hom ≫ pullback.fst c s ≫ inv (pullback.fst c tk) := by
  intro a
  apply (cancel_mono (pullback.fst c tk)).mp
  simp only [Category.assoc, baseChangeSnd_fst', κ_hom_fst, pullbackCurveIso_hom_fst_assoc,
    IsIso.inv_hom_id, Category.comp_id]

end Projections

/-- The finite-cover comparisons give the same projection from the larger
original coefficient test to the smaller native compactification. -/
theorem curveIsoScalarTower_projection
    {C CE CF S SE SF : Scheme.{u}} {c : C ⟶ S}
    {cE : CE ⟶ SE} {cF : CF ⟶ SF} {sE : SE ⟶ S} {sF : SF ⟶ S} {s : SF ⟶ SE}
    (hs : s ≫ sE = sF)
    (eE : CE ≅ pullback c sE) (eF : CF ≅ pullback c sF)
    (eEF : CF ≅ pullback cE s)
    (heE : eE.hom ≫ pullback.snd c sE = cE)
    (heF : eF.hom ≫ pullback.snd c sF = cF)
    (heEF : eEF.hom ≫ pullback.snd cE s = cF)
    (hp : eEF.hom ≫ pullback.fst cE s ≫ eE.hom ≫ pullback.fst c sE =
      eF.hom ≫ pullback.fst c sF) :
    let r := pullback.lift (pullback.fst c sF) (pullback.snd c sF ≫ s)
      (by rw [Category.assoc, hs, pullback.condition])
    eF.inv ≫ eEF.hom ≫ pullback.fst cE s = r ≫ eE.inv := by
  intro r
  have hr₁ : r ≫ pullback.fst c sE = pullback.fst c sF := pullback.lift_fst _ _ _
  have hr₂ : r ≫ pullback.snd c sE = pullback.snd c sF ≫ s := pullback.lift_snd _ _ _
  have h : (eF.inv ≫ eEF.hom ≫ pullback.fst cE s) ≫ eE.hom = r := by
    apply pullback.hom_ext
    · calc
        _ = eF.inv ≫ (eEF.hom ≫ pullback.fst cE s ≫ eE.hom ≫ pullback.fst c sE) := by
          simp only [Category.assoc]
        _ = eF.inv ≫ eF.hom ≫ pullback.fst c sF := congrArg (eF.inv ≫ ·) hp
        _ = _ := (eF.inv_hom_id_assoc _).trans hr₁.symm
    · calc
        _ = eF.inv ≫ (eEF.hom ≫ pullback.fst cE s ≫ eE.hom ≫ pullback.snd c sE) := by
          simp only [Category.assoc]
        _ = eF.inv ≫ (eEF.hom ≫ pullback.fst cE s ≫ cE) := by
          rw [heE]
        _ = eF.inv ≫ (eEF.hom ≫ pullback.snd cE s ≫ s) := by
          rw [pullback.condition]
        _ = eF.inv ≫ (cF ≫ s) := by
          rw [← Category.assoc eEF.hom (pullback.snd cE s) s, heEF]
        _ = (eF.inv ≫ cF) ≫ s := (Category.assoc _ _ _).symm
        _ = (pullback.snd c sF) ≫ s := congrArg (· ≫ s)
          ((congrArg (eF.inv ≫ ·) heF.symm).trans (eF.inv_hom_id_assoc _))
        _ = _ := hr₂.symm
  have h' := congrArg (· ≫ eE.inv) h
  rw [Category.assoc, eE.hom_inv_id, Category.comp_id] at h'
  exact h'

section RawComparison

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (c' : Y ⟶ Spec (.of L))
  {d d' : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (D' : RelEffCartierDiv c' d' (𝟙 (Spec (.of L))))

local notation "s" => specMap K L
local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity s
local notation "i" => modulusCurveMap D
local notation "iL" => modulusCurveMap DL
local notation "i'" => modulusCurveMap D'
local notation "t" => 𝟙 (Spec (CommRingCat.of L))
local notation "tk" => 𝟙 (Spec (CommRingCat.of K))

variable (e : Y ≅ Limits.pullback c (specMap K L))
  (he : e.hom ≫ baseChange K c L = c')
  (b : D'.I.subscheme ≅ (D.changeBaseOfIdentity (specMap K L)).I.subscheme)
  (w : modulusCurveMap D' ≫ e.hom =
    b.hom ≫ modulusCurveMap (D.changeBaseOfIdentity (specMap K L)))

/-- The original coefficient comparison pulls back along the projection to the native curve. -/
theorem originalCoefficientClasses_isPulledBack
    (z : Classes (modulusBaseChange c' i' t)) :
    let a : Over.mk s ⟶ Over.mk (t ≫ s) := Over.homMk (𝟙 _)
      (by rw [Category.id_comp, Category.id_comp])
    let zL := (modulusCurveIsoClassesEquiv e he b w t).symm z
    let z0 := divisorScalarExtensionClassesEquiv c D L t zL
    IsPulledBack (e.inv ≫ inv (pullback.fst c' t)) z
      (((modulusPicardGroupPresheaf c i).map a.op).hom z0) := by
  intro a zL z0
  have h := (modulusCurveIsoClassesEquiv_symm_isPulledBack c c' D D' e he b w t z).comp
    (divisorScalarExtensionClassesEquiv_isPulledBack c D t zL)
  have h' := h.comp (modulusPicardGroupPresheaf_map_pullback c i a z0)
  change IsPulledBack
    (baseChangeSnd c (⟨𝟙 _, Over.w a⟩ : SchemeHomOver s (t ≫ s)) ≫
      (κ c L t).inv ≫ (pullbackCurveIso e he t).inv) z _ at h'
  rw [scalarCurveIso_compareProjection c c' e he] at h'
  exact h'

/-- The extended class is pullback through the actual smaller compactification. -/
theorem extendedCoefficientClasses_isPulledBack
    (z : Classes (modulusBaseChange c i tk)) :
    let a : Over.mk (t ≫ s) ⟶ Over.mk tk := Over.homMk s
      (by
        change s ≫ tk = t ≫ s
        exact (Category.comp_id s).trans (Category.id_comp s).symm)
    let z0 := ((modulusPicardGroupPresheaf c i).map a.op).hom z
    let zL := (divisorScalarExtensionClassesEquiv c D L t).symm z0
    IsPulledBack (pullback.fst c' t ≫ e.hom ≫ pullback.fst c s ≫ inv (pullback.fst c tk))
      z (modulusCurveIsoClassesEquiv e he b w t zL) := by
  intro a z0 zL
  have h := (modulusPicardGroupPresheaf_map_pullback c i a z).comp
    (divisorScalarExtensionClassesEquiv_symm_isPulledBack c D t z0)
  have h' := h.comp (modulusCurveIsoClassesEquiv_isPulledBack c c' D D' e he b w t zL)
  change IsPulledBack ((pullbackCurveIso e he t).hom ≫ (κ c L t).hom ≫
    baseChangeSnd c (⟨s, Over.w a⟩ : SchemeHomOver (t ≫ s) tk)) z _ at h'
  rw [scalarCurveIso_restrictProjection c c' e he] at h'
  exact h'

end RawComparison

section ZeroComparison

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (c' : Y ⟶ Spec (.of L))
  {d d' : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (D' : RelEffCartierDiv c' d' (𝟙 (Spec (.of L))))

local notation "s" => specMap K L
local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity s
local notation "i" => modulusCurveMap D
local notation "iL" => modulusCurveMap DL
local notation "i'" => modulusCurveMap D'
local notation "t" => 𝟙 (Spec (CommRingCat.of L))
local notation "tk" => 𝟙 (Spec (CommRingCat.of K))
local notation "T" => Over.mk t
local notation "S" => Over.mk tk

variable (e : Y ≅ Limits.pullback c (specMap K L))
  (he : e.hom ≫ baseChange K c L = c')
  (b : D'.I.subscheme ≅ (D.changeBaseOfIdentity (specMap K L)).I.subscheme)
  (w : modulusCurveMap D' ≫ e.hom =
    b.hom ≫ modulusCurveMap (D.changeBaseOfIdentity (specMap K L)))

/-- The coefficient test is the identity test with its structural map composed
with the field inclusion. The comparison is the identity on the test scheme. -/
def coefficientIdentityTest : Over.mk s ⟶ (Over.map s).obj T :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (t ≫ s) = s
    exact (Category.id_comp _).trans (Category.id_comp s))

/-- The original coefficient inclusion into the identity test over the smaller field. -/
def coefficientTestToIdentity : (Over.map s).obj T ⟶ S :=
  Over.homMk s ((Category.comp_id s).trans (Category.id_comp s).symm)

/-- Reinterpret the class on the scalar-extended compactification as a class
on the original curve over the same coefficient test. -/
def originalCoefficientZeroClass
    (z : modulusPicardZeroSubgroup c' i' T) :
    modulusPicardZeroSubgroup c i (Over.mk s) := by
  let a := coefficientIdentityTest (K := K) (L := L)
  let zL := (modulusCurveIsoZeroClassesEquiv e he b w T).symm z
  let z0 := ((modulusPicardZeroGroup_divisorScalarExtensionIso (c := c) D L).hom.app
    (op T)).hom zL
  exact ((modulusPicardZeroGroupPresheaf c i).map a.op).hom z0

/-- Extend a degree-zero representative along the actual coefficient and curve maps. -/
def extendedCoefficientZeroClass
    (z : modulusPicardZeroSubgroup c i S) :
    modulusPicardZeroSubgroup c' i' T := by
  let a := coefficientTestToIdentity (K := K) (L := L)
  let z0 := ((modulusPicardZeroGroupPresheaf c i).map a.op).hom z
  let zL := ((modulusPicardZeroGroup_divisorScalarExtensionIso (c := c) D L).inv.app
    (op T)).hom z0
  exact modulusCurveIsoZeroClassesEquiv e he b w T zL

/-- The original degree-zero comparison retains the full rigidified pullback. -/
theorem originalCoefficientZeroClass_isPulledBack
    (z : modulusPicardZeroSubgroup c' i' T) :
    IsPulledBack (e.inv ≫ inv (pullback.fst c' t)) z.val
      (originalCoefficientZeroClass c c' D D' e he b w z).val :=
  originalCoefficientClasses_isPulledBack c c' D D' e he b w z.val

/-- The extended degree-zero comparison retains the full rigidified pullback. -/
theorem extendedCoefficientZeroClass_isPulledBack
    (z : modulusPicardZeroSubgroup c i S) :
    IsPulledBack (pullback.fst c' t ≫ e.hom ≫ pullback.fst c s ≫ inv (pullback.fst c tk))
      z.val (extendedCoefficientZeroClass c c' D D' e he b w z).val :=
  extendedCoefficientClasses_isPulledBack c c' D D' e he b w z.val

end ZeroComparison

section Tower

variable {K E F : Type u} [Field K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] {C CE CF : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) (cE : CE ⟶ Spec (.of E)) (cF : CF ⟶ Spec (.of F))
  {d dE dF : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (DE : RelEffCartierDiv cE dE (𝟙 (Spec (.of E))))
  (DF : RelEffCartierDiv cF dF (𝟙 (Spec (.of F))))

local notation "sE" => specMap K E
local notation "sF" => specMap K F
local notation "sEF" => specMap E F
local notation "tE" => 𝟙 (Spec (CommRingCat.of E))
local notation "tF" => 𝟙 (Spec (CommRingCat.of F))
local notation "TE" => Over.mk tE
local notation "TF" => Over.mk tF

variable (eE : CE ≅ Limits.pullback c (specMap K E)) (eF : CF ≅ Limits.pullback c (specMap K F))
  (eEF : CF ≅ Limits.pullback cE (specMap E F))
  (heE : eE.hom ≫ baseChange K c E = cE) (heF : eF.hom ≫ baseChange K c F = cF)
  (heEF : eEF.hom ≫ baseChange E cE F = cF)
  (bE : DE.I.subscheme ≅ (D.changeBaseOfIdentity (specMap K E)).I.subscheme)
  (bF : DF.I.subscheme ≅ (D.changeBaseOfIdentity (specMap K F)).I.subscheme)
  (bEF : DF.I.subscheme ≅ (DE.changeBaseOfIdentity (specMap E F)).I.subscheme)
  (wE : modulusCurveMap DE ≫ eE.hom =
    bE.hom ≫ modulusCurveMap (D.changeBaseOfIdentity (specMap K E)))
  (wF : modulusCurveMap DF ≫ eF.hom =
    bF.hom ≫ modulusCurveMap (D.changeBaseOfIdentity (specMap K F)))
  (wEF : modulusCurveMap DF ≫ eEF.hom =
    bEF.hom ≫ modulusCurveMap (DE.changeBaseOfIdentity (specMap E F)))

/-- The two routes through the coefficient tower give the same full,
rigidified degree-zero class on the original curve. -/
theorem originalCoefficientZeroClass_tower
    (f : Over.mk sF ⟶ Over.mk sE) (hf : f.left = sEF)
    (hp : eEF.hom ≫ pullback.fst cE sEF ≫ eE.hom ≫ pullback.fst c sE =
      eF.hom ≫ pullback.fst c sF)
    (z : modulusPicardZeroSubgroup cE (modulusCurveMap DE) TE) :
    originalCoefficientZeroClass c cF D DF eF heF bF wF
        (extendedCoefficientZeroClass cE cF DE DF eEF heEF bEF wEF z) =
      ((modulusPicardZeroGroupPresheaf c (modulusCurveMap D)).map f.op).hom
        (originalCoefficientZeroClass c cE D DE eE heE bE wE z) := by
  let zE := originalCoefficientZeroClass c cE D DE eE heE bE wE z
  let zF := extendedCoefficientZeroClass cE cF DE DF eEF heEF bEF wEF z
  let z' := originalCoefficientZeroClass c cF D DF eF heF bF wF zF
  let z'' := ((modulusPicardZeroGroupPresheaf c (modulusCurveMap D)).map f.op).hom zE
  let a : SchemeHomOver sF sE := ⟨f.left, Over.w f⟩
  let r := baseChangeSnd c a
  let q := inv (pullback.fst cE tE)
  have hs : sEF ≫ sE = sF := (congrArg (· ≫ sE) hf).symm.trans (Over.w f)
  let r' := pullback.lift (pullback.fst c sF) (pullback.snd c sF ≫ sEF)
    (by rw [Category.assoc, hs, pullback.condition])
  have hr : r = r' := by
    apply pullback.hom_ext
    · rw [baseChangeSnd_fst', pullback.lift_fst]
    · rw [baseChangeSnd_snd', pullback.lift_snd]
      exact congrArg (pullback.snd c sF ≫ ·) hf
  have hgeom : eF.inv ≫ eEF.hom ≫ pullback.fst cE sEF = r ≫ eE.inv :=
    (curveIsoScalarTower_projection hs eE eF eEF heE heF heEF hp).trans
      (congrArg (· ≫ eE.inv) hr.symm)
  have hext := extendedCoefficientZeroClass_isPulledBack cE cF DE DF eEF heEF bEF wEF z
  have hsum := hext.comp (originalCoefficientZeroClass_isPulledBack c cF D DF eF heF bF wF zF)
  have hpart := originalCoefficientZeroClass_isPulledBack c cE D DE eE heE bE wE z
  have hres := hpart.comp (modulusPicardGroupPresheaf_map_pullback c (modulusCurveMap D) f zE.val)
  have hcurve :
      (eF.inv ≫ inv (pullback.fst cF tF)) ≫
          (pullback.fst cF tF ≫ eEF.hom ≫ pullback.fst cE sEF ≫ q) =
        r ≫ (eE.inv ≫ q) := by
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact (by simpa only [Category.assoc] using congrArg (· ≫ q) hgeom)
  have hsum' : IsPulledBack (r ≫ (eE.inv ≫ q)) z.val z'.val := hcurve ▸ hsum
  apply Subtype.ext
  exact hsum'.eq hres

end Tower

section Points

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))

/-- The point classifying a specified degree-zero rigidified bundle. -/
def pointOfRawClass {T : Over (Spec (.of K))}
    (z : modulusPicardZeroSubgroup c (modulusCurveMap D) T) :
    T ⟶ (groupScheme c D).X :=
  (pointEquiv c D T).symm
    (((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (modulusPicardZeroGroupPresheaf c (modulusCurveMap D))).app (op T)).hom z)

/-- Precomposing the original point restricts its specified representative. -/
theorem pointOfRawClass_comp {T T' : Over (Spec (.of K))} (f : T' ⟶ T)
    (z : modulusPicardZeroSubgroup c (modulusCurveMap D) T) :
    f ≫ pointOfRawClass c D z =
      pointOfRawClass c D
        (((modulusPicardZeroGroupPresheaf c (modulusCurveMap D)).map f.op).hom z) :=
  pointEquiv_of_raw_comp c D f z

end Points

section ExtendedPoints

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (c' : Y ⟶ Spec (.of L))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c']
  {d d' : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (D' : RelEffCartierDiv c' d' (𝟙 (Spec (.of L))))

local notation "s" => specMap K L
local notation "cL" => baseChange K c L
local notation "DL" => D.changeBaseOfIdentity s
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "S" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

variable (e : Y ≅ Limits.pullback c (specMap K L))
  (he : e.hom ≫ baseChange K c L = c')
  (b : D'.I.subscheme ≅ (D.changeBaseOfIdentity (specMap K L)).I.subscheme)
  (w : modulusCurveMap D' ≫ e.hom =
    b.hom ≫ modulusCurveMap (D.changeBaseOfIdentity (specMap K L)))

/-- Extending the specified representative gives the actual scalar
extension on the Jacobian, then transport to the chosen model. -/
theorem extendedCoefficientZeroClass_point
    (z : modulusPicardZeroSubgroup c (modulusCurveMap D) S) :
    let a := coefficientTestToIdentity (K := K) (L := L)
    (groupScalarExtensionPointEquiv c D L T).symm (a ≫ pointOfRawClass c D z) ≫
        (groupSchemeCurveIso cL c' DL D' e he b w).hom.hom.hom.hom =
      pointOfRawClass c' D' (extendedCoefficientZeroClass c c' D D' e he b w z) := by
  intro a
  let z0 := ((modulusPicardZeroGroupPresheaf c (modulusCurveMap D)).map a.op).hom z
  let τ := (modulusPicardZeroGroup_divisorScalarExtensionIso (c := c) D L).app (op T)
  let zL := τ.inv.hom z0
  have hτ : τ.hom.hom zL = z0 := τ.commGroupIsoToMulEquiv.apply_symm_apply z0
  have hs :
      groupScalarExtensionPointEquiv c D L T (pointOfRawClass cL DL zL) =
        a ≫ pointOfRawClass c D z :=
    (groupScalarExtensionPointEquiv_raw c D T zL).trans
      ((congrArg (pointOfRawClass c D) hτ).trans (pointOfRawClass_comp c D a z).symm)
  have hpoint : (groupScalarExtensionPointEquiv c D L T).symm (a ≫ pointOfRawClass c D z) =
      pointOfRawClass cL DL zL :=
    (groupScalarExtensionPointEquiv c D L T).symm_apply_eq.mpr hs.symm
  exact (congrArg (· ≫ (groupSchemeCurveIso cL c' DL D' e he b w).hom.hom.hom.hom) hpoint).trans
    (groupSchemeCurveIso_classifies_raw cL c' DL D' e he b w zL)

end ExtendedPoints

end AlgebraicGeometry.GeneralizedJacobian
