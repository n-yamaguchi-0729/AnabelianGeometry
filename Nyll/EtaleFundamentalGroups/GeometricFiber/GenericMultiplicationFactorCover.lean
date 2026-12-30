/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Geometry.Torsion.ConstantMultiplicationFactor
public import Nyll.AbelianVarieties.Geometry.Torsion.Degree
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMultiplicationCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UnitSectionFiberComparison

/-! # The generic multiplication cover maps to its actual finite étale factor -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.FiniteEtale

universe u

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {R : Type u} [CommRing R] {J H : Scheme.{u}}
  {f : J ⟶ Spec (.of R)} {G : RelativeGroupLaw R f} {n : ℕ}
  {h : H ⟶ Spec (.of R)} {π : G.schemeKer n ⟶ H}
  (D : G.ConstantMultiplicationFactor n h π)

local notation "e" => Subtype.val (G.one (𝟙 (Spec (CommRingCat.of R))))
local notation "m" => G.schemeNsmul n
local notation "i" => pullback.fst m e

/-- The actual finite étale factor of multiplication, as a cover of the total space. -/
def totalCover : FiniteEtale J := by
  let : IsFiniteEtale D.r := D.isFiniteEtale_r
  exact FiniteEtale.mk D.r

variable {F : Type u} [Field F] (η : Spec (.of F) ⟶ Spec (.of R))

local notation "pη" => pullback.fst f η
local notation "mη" => RelativeGroupLaw.schemeNsmul (RelativeGroupLaw.baseChange η G) n
/-- The quotient map after base change lies over the generic multiplication map. -/
theorem genericCoverMap_comm : (pη ≫ D.q.val) ≫ D.r = mη ≫ pη := by
  calc
    _ = pη ≫ (D.q.val ≫ D.r) := Category.assoc _ _ _
    _ = pη ≫ m := congrArg (pη ≫ ·) D.comp_eq
    _ = mη ≫ pη := (G.isPullback_baseChange_schemeNsmul η n).w.symm

variable [hproper : IsProper (pullback.snd f η)] [hsmooth : Smooth (pullback.snd f η)]
  (hc : G.IsCommutative) (hn : IsUnit (n : F))

local notation "Cη" => @RelativeGroupLaw.unitMultiplicationCover F _ _ _
  (baseChangeStr η f) hproper hsmooth (RelativeGroupLaw.baseChange η G)
  (IsCommutative.baseChange η hc) n hn

/-- The generic multiplication cover maps to the restriction of the actual
total-space factor via the given factorization of the total multiplication map. -/
def genericCoverMap : Cη ⟶ (FiniteEtale.pullback pη).obj D.totalCover :=
  MorphismProperty.Over.homMk
    (pullback.lift (pη ≫ D.q.val) mη (D.genericCoverMap_comm η))
    (pullback.lift_snd _ _ _)

theorem genericCoverMap_fst :
    (D.genericCoverMap η hc hn).left ≫ pullback.fst D.r pη = pη ≫ D.q.val :=
  pullback.lift_fst _ _ _

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ Spec (.of F))

local notation "xη" =>
  Subtype.val (RelativeGroupLaw.one (RelativeGroupLaw.baseChange η G) basePoint)
local notation "aη" => basePoint ≫ η

/-- A point of the generic multiplication fibre satisfies the original kernel equation. -/
theorem genericKernelPoint_comm (z : (fiber xη).obj Cη) :
    ((fiberObjEquivHom xη Cη z).left ≫ pη) ≫ m = aη ≫ e := by
  let b := fiberObjEquivHom xη Cη z
  have hb : b.left ≫ mη = xη := b.w
  calc
    _ = b.left ≫ (pη ≫ m) := Category.assoc _ _ _
    _ = b.left ≫ (mη ≫ pη) :=
      congrArg (b.left ≫ ·) (G.isPullback_baseChange_schemeNsmul η n).w.symm
    _ = (b.left ≫ mη) ≫ pη := (Category.assoc _ _ _).symm
    _ = xη ≫ pη := congrArg (· ≫ pη) hb
    _ = aη ≫ e := baseChange_unit_point_fst G η basePoint

/-- A geometric point in the actual generic multiplication fibre over the
unit, regarded as a point of the original total-space multiplication kernel. -/
def genericKernelPoint (z : (fiber xη).obj Cη) : SchemeHomOver aη (G.schemeKerStr n) :=
  ⟨pullback.lift ((fiberObjEquivHom xη Cη z).left ≫ pη) aη
      (genericKernelPoint_comm (G := G) η hc hn basePoint z), pullback.lift_snd _ _ _⟩

theorem genericKernelPoint_fst (z : (fiber xη).obj Cη) :
    (genericKernelPoint (G := G) η hc hn basePoint z).val ≫ i =
      (fiberObjEquivHom xη Cη z).left ≫ pη :=
  pullback.lift_fst _ _ _

/-- The literal lift is determined by its original torsion point and scalar map. -/
theorem genericKernelPoint_eq_of_projections (z : (fiber xη).obj Cη)
    (k : Spec (.of Ω) ⟶ G.schemeKer n)
    (h₁ : k ≫ i = (fiberObjEquivHom xη Cη z).left ≫ pη)
    (h₂ : k ≫ G.schemeKerStr n = aη) :
    (genericKernelPoint (G := G) η hc hn basePoint z).val = k := by
  apply pullback.hom_ext
  · exact (genericKernelPoint_fst (G := G) η hc hn basePoint z).trans h₁.symm
  · exact (genericKernelPoint (G := G) η hc hn basePoint z).property.trans h₂.symm

/-- The map on geometric points is the actual map from the multiplication
kernel into the unit fibre of the finite étale factor. -/
theorem genericCoverMap_point_fst (z : (fiber xη).obj Cη) :
    (fiberObjEquivHom xη ((FiniteEtale.pullback pη).obj D.totalCover)
        ((fiber xη).map (D.genericCoverMap η hc hn) z)).left ≫ pullback.fst D.r pη =
      ((genericKernelPoint (G := G) η hc hn basePoint z).val ≫ D.unitMap) ≫ pullback.fst D.r e := by
  let b := fiberObjEquivHom xη Cη z
  let U := (FiniteEtale.pullback pη).obj D.totalCover
  let β := D.genericCoverMap η hc hn
  let k := (genericKernelPoint (G := G) η hc hn basePoint z).val
  have hnat : (fiberObjEquivHom xη U ((fiber xη).map β z)).left = b.left ≫ β.left :=
    (congrArg (fun a : Over.mk xη ⟶ U.toComma => a.left)
      (fiberObjEquivHom_naturality xη β z)).symm
  calc
    _ = (b.left ≫ β.left) ≫ pullback.fst D.r pη := congrArg (· ≫ pullback.fst D.r pη) hnat
    _ = b.left ≫ (β.left ≫ pullback.fst D.r pη) := Category.assoc _ _ _
    _ = b.left ≫ (pη ≫ D.q.val) := congrArg (b.left ≫ ·) (D.genericCoverMap_fst η hc hn)
    _ = (b.left ≫ pη) ≫ D.q.val := (Category.assoc _ _ _).symm
    _ = (k ≫ i) ≫ D.q.val :=
      congrArg (· ≫ D.q.val) (genericKernelPoint_fst (G := G) η hc hn basePoint z).symm
    _ = k ≫ (i ≫ D.q.val) := Category.assoc _ _ _
    _ = k ≫ (D.unitMap ≫ pullback.fst D.r e) := congrArg (k ≫ ·) D.unitPullback.w
    _ = _ := (Category.assoc _ _ _).symm

/-- A point of the original kernel having the given section in the unit
fibre maps to the geometric point defined by the same section. -/
theorem genericCoverMap_point_eq_section (z : (fiber xη).obj Cη)
    (σ : Spec (.of R) ⟶ pullback D.r e) (hσ : σ ≫ pullback.snd D.r e = 𝟙 _)
    (hz : (genericKernelPoint (G := G) η hc hn basePoint z).val ≫ D.unitMap = aη ≫ σ) :
    (fiber xη).map (D.genericCoverMap η hc hn) z =
      unitSectionGeometricPoint pη e xη aη (baseChange_unit_point_fst G η basePoint)
        D.totalCover σ hσ := by
  let W := D.totalCover
  let U := (FiniteEtale.pullback pη).obj W
  let u := (fiber xη).map (D.genericCoverMap η hc hn) z
  let v := unitSectionGeometricPoint pη e xη aη (baseChange_unit_point_fst G η basePoint) W σ hσ
  change u = v
  apply (fiberObjEquivHom xη U).injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (D.genericCoverMap_point_fst η hc hn basePoint z).trans
      ((congrArg (· ≫ pullback.fst D.r e) hz).trans
        (unitSectionGeometricPoint_fst pη e xη aη
          (baseChange_unit_point_fst G η basePoint) W σ hσ).symm)
  · exact (fiberObjEquivHom xη U u).w.trans (fiberObjEquivHom xη U v).w.symm

section Labels

variable {P : Type u} {π' : G.schemeKer n ⟶ Spec (.of (P → R))}
  (D' : G.ConstantMultiplicationFactor n (Spec.algebraMap R (P → R)) π')

omit [hproper : IsProper (pullback.snd f η)] [hsmooth : Smooth (pullback.snd f η)] in
/-- The geometric point of the generic factor at a given constant label. -/
def genericConstantLabelPoint (label : P) :
    (fiber xη).obj ((FiniteEtale.pullback pη).obj D'.totalCover) :=
  let σ := unitConstantLabelSection e D'.totalCover D'.unitIso label
  let hσ := unitConstantLabelSection_comp e D'.totalCover D'.unitIso D'.unitIso_over label
  unitSectionGeometricPoint pη e xη aη (baseChange_unit_point_fst G η basePoint) D'.totalCover σ hσ

/-- A label computed in the original kernel coordinates is the actual
constant-section label of the image in the generic factor cover. -/
theorem genericCoverMap_point_eq_label
    (z : (fiber xη).obj Cη) (label : P)
    (hz : ((genericKernelPoint (G := G) η hc hn basePoint z).val ≫ D'.unitMap) ≫ D'.unitIso.hom =
      aη ≫ Spec.map (CommRingCat.ofHom (Pi.evalAlgHom R (fun _ : P => R) label).toRingHom)) :
    (fiber xη).map (D'.genericCoverMap η hc hn) z =
      D'.genericConstantLabelPoint η basePoint label := by
  let σ := unitConstantLabelSection e D'.totalCover D'.unitIso label
  let hσ := unitConstantLabelSection_comp e D'.totalCover D'.unitIso D'.unitIso_over label
  apply D'.genericCoverMap_point_eq_section η hc hn basePoint z σ hσ
  apply (cancel_mono D'.unitIso.hom).mp
  exact hz.trans (unitConstantLabelSection_hom e D'.totalCover D'.unitIso aη label).symm

omit [hproper : IsProper (pullback.snd f η)] [hsmooth : Smooth (pullback.snd f η)] in
/-- Equality of the actual generic factor points retains equality of labels. -/
theorem genericConstantLabelPoint_injective :
    Function.Injective (D'.genericConstantLabelPoint η basePoint) := by
  classical
  intro p q hpq
  let W := D'.totalCover
  let U := (FiniteEtale.pullback pη).obj W
  let σ (j : P) := unitConstantLabelSection e W D'.unitIso j
  let hσ (j : P) := unitConstantLabelSection_comp e W D'.unitIso D'.unitIso_over j
  let getPoint (z : (fiber xη).obj U) :=
    (fiberObjEquivHom xη U z).left ≫ pullback.fst D'.r pη
  have hview (j : P) : getPoint (D'.genericConstantLabelPoint η basePoint j) =
      (aη ≫ σ j) ≫ pullback.fst D'.r e :=
    unitSectionGeometricPoint_fst pη e xη aη
      (baseChange_unit_point_fst G η basePoint) W (σ j) (hσ j)
  have : Mono (e ≫ f) := by rw [(G.one (𝟙 _)).property]; infer_instance
  have : Mono e := mono_of_mono e f
  have : Mono (pullback.fst D'.r e) := inferInstance
  have hsections : aη ≫ σ p = aη ≫ σ q := (cancel_mono (pullback.fst D'.r e)).mp
    ((hview p).symm.trans ((congrArg getPoint hpq).trans (hview q)))
  let ε (j : P) := CommRingCat.ofHom (Pi.evalAlgHom R (fun _ : P => R) j).toRingHom
  have heval : aη ≫ Spec.map (ε p) = aη ≫ Spec.map (ε q) :=
    ((unitConstantLabelSection_hom e W D'.unitIso aη p).symm.trans
      (congrArg (· ≫ D'.unitIso.hom) hsections)).trans
        (unitConstantLabelSection_hom e W D'.unitIso aη q)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective aη
  have hrings : ε p ≫ ψ = ε q ≫ ψ := Spec.map_injective (by
    calc
      _ = Spec.map ψ ≫ Spec.map (ε p) := Spec.map_comp _ _
      _ = aη ≫ Spec.map (ε p) := congrArg (· ≫ Spec.map (ε p)) hψ
      _ = aη ≫ Spec.map (ε q) := heval
      _ = Spec.map ψ ≫ Spec.map (ε q) := congrArg (· ≫ Spec.map (ε q)) hψ.symm
      _ = _ := (Spec.map_comp _ _).symm)
  by_contra hpne
  let δ : P → R := Pi.single p 1
  have hδ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hrings) δ
  change ψ.hom (δ p) = ψ.hom (δ q) at hδ
  have hδp : δ p = 1 := by simp only [δ, Pi.single_eq_same]
  have hδq : δ q = 0 := by simp only [δ, Pi.single_eq_of_ne (Ne.symm hpne)]
  rw [hδp, hδq, map_one, map_zero] at hδ
  exact one_ne_zero hδ

end Labels

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
