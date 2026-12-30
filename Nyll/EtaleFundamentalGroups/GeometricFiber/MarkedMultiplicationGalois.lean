/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianMultiplicationSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMonodromyKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ExtendedFiberGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UnitSectionFiberComparison
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.TowerPointComparison

/-! # Galois action on the actual marked multiplication cover -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale GoodReductionJacobian NeronModelInfra
open ProCGroups

universe u

namespace AlgebraicGeometry.FiniteEtale

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [IsSepClosure F K] [IsSepClosed K]
  {X : Scheme.{u}} (mark : Spec (.of F) ⟶ X)

local notation "markedLift" => (Spec.algebraMap F K ≫ mark)

/-- Conjugation by the rational point's actual Galois section acts on the
specified lifted point by its coefficient action. -/
theorem rationalPoint_conjugate_eval
    (W : FiniteEtale X) (z : (fiber markedLift).obj W)
    (w : Spec (.of F) ⟶ W.left)
    (hz : (fiberObjEquivHom markedLift W z).left = Spec.algebraMap F K ≫ w)
    (σ : Gal(K/F)) (a b : π₁ᵉᵗ(markedLift))
    (h : b = fieldSourceAbsoluteGaloisHom F K mark σ * a *
      (fieldSourceAbsoluteGaloisHom F K mark σ)⁻¹) :
    (fiberObjEquivHom markedLift W (b • z)).left =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (fiberObjEquivHom markedLift W (a • z)).left := by
  let g := fieldSourceAbsoluteGaloisHom F K mark σ
  let coeff := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hpoint (v : (fiber markedLift).obj W) :
      (fiberObjEquivHom markedLift W (g • v)).left =
        coeff ≫ (fiberObjEquivHom markedLift W v).left :=
    fundamentalGroupHom_point_of_point_action mark (Spec.algebraMap F K)
      (suppliedGaloisEquivFundamentalGroup F K σ) σ.toRingHom
      (suppliedGaloisEquivFundamentalGroup_point F K σ) W v
  have hφ : coeff ≫ Spec.algebraMap F K = Spec.algebraMap F K := by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F K)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun a : F →+* K => Spec.map (CommRingCat.ofHom a))
      (RingHom.ext σ.commutes)
  have hfixed : g • z = z := by
    apply (fiberObjEquivHom markedLift W).injective
    apply Over.OverMorphism.ext
    calc
      _ = coeff ≫ (fiberObjEquivHom markedLift W z).left := hpoint z
      _ = (coeff ≫ Spec.algebraMap F K) ≫ w :=
        (congrArg (coeff ≫ ·) hz).trans (Category.assoc _ _ _).symm
      _ = _ := (congrArg (· ≫ w) hφ).trans hz.symm
  have hinv : g⁻¹ • z = z :=
    (congrArg (g⁻¹ • ·) hfixed.symm).trans (inv_smul_smul g z)
  change b = g * a * g⁻¹ at h
  rw [h, mul_smul, mul_smul, hinv]
  exact hpoint (a • z)

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

/-- Carry a point of a pulled-back cover to its actual point over the original scheme. -/
def pointedPullbackFiberPoint {L : Type u} [Field L] {Y Z : Scheme.{u}}
    (f : Y ⟶ Z) (x : Spec (.of L) ⟶ Y) (y : Spec (.of L) ⟶ Z) (h : x ≫ f = y)
    (W : FiniteEtale Z) (v : (fiber x).obj ((pullback f).obj W)) : (fiber y).obj W :=
  (eqToIso (congrArg fiber h)).hom.app W ((pullbackFiberIso f x).hom.app W v)

theorem pointedPullbackFiberPoint_left {L : Type u} [Field L] [IsSepClosed L]
    {Y Z : Scheme.{u}} (f : Y ⟶ Z) (x : Spec (.of L) ⟶ Y) (y : Spec (.of L) ⟶ Z)
    (h : x ≫ f = y) (W : FiniteEtale Z) (v : (fiber x).obj ((pullback f).obj W)) :
    (fiberObjEquivHom y W (pointedPullbackFiberPoint f x y h W v)).left =
      (fiberObjEquivHom x ((pullback f).obj W) v).left ≫ Limits.pullback.fst W.hom f := by
  subst y
  exact pullbackFiberIso_hom_fiberObjEquivHom_left f x W v

theorem pointedPullbackFiberPoint_smul {L : Type u} [Field L]
    {Y Z : Scheme.{u}} (f : Y ⟶ Z) (x : Spec (.of L) ⟶ Y) (y : Spec (.of L) ⟶ Z)
    (h : x ≫ f = y) (W : FiniteEtale Z) (v : (fiber x).obj ((pullback f).obj W))
    (g : π₁ᵉᵗ(x)) :
    pointedPullbackFiberPoint f x y h W (g • v) =
      (pointedFundamentalGroupHom f x y h g) • pointedPullbackFiberPoint f x y h W v := by
  subst y
  exact pullbackFiberIso_hom_fundamentalGroupHom_apply f x g W v

end AlgebraicGeometry.FiniteEtale

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

open GoodReductionJacobian.RelativeGroupLaw

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [IsSepClosure F K] [IsSepClosed K]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of F)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw F f) (hc : G.IsCommutative)

local notation "bmap" => Spec.algebraMap F K
local notation "geomGroup" => RelativeGroupLaw.baseChange (Spec.algebraMap F K) G
local notation "geomComm" => IsCommutative.baseChange (Spec.algebraMap F K) hc
local notation "unitF" => Subtype.val (RelativeGroupLaw.one G (𝟙 (Spec (CommRingCat.of F))))
local notation "unitK" => Subtype.val (RelativeGroupLaw.one geomGroup (𝟙 (Spec (CommRingCat.of K))))
/-- The original projection of the geometric group at the rational unit. -/
def unitGeomToBase : π₁ᵉᵗ(unitK) →ₜ* π₁ᵉᵗ(bmap ≫ unitF) :=
  pointedFundamentalGroupHom (pullback.fst f bmap) unitK (bmap ≫ unitF)
    ((baseChange_unit_point_fst G bmap (𝟙 _)).trans
      (congrArg (· ≫ unitF) (Category.id_comp bmap)))

local instance properGeometricProjection : IsProper (baseChangeStr bmap f) :=
  inferInstanceAs (IsProper (Limits.pullback.snd f bmap))

local instance smoothGeometricProjection : Smooth (baseChangeStr bmap f) :=
  inferInstanceAs (Smooth (Limits.pullback.snd f bmap))

/-- The original torsion monodromy is coefficient-equivariant for the actual
arithmetic conjugation supplied by the rational unit. -/
theorem multiplicationMonodromy_rationalUnit_conjugate
    (n : unitIndices F) (σ : Gal(K/F)) (a b : π₁ᵉᵗ(unitK))
    (h : unitGeomToBase G b = fieldSourceAbsoluteGaloisHom F K unitF σ *
      unitGeomToBase G a * (fieldSourceAbsoluteGaloisHom F K unitF σ)⁻¹) :
    let nK : unitIndices K := ⟨n.val, by
      change IsUnit ((n.val : ℕ) : K)
      simpa only [map_natCast] using n.property.map (algebraMap F K)⟩
    let E := G.algPointsBaseChangeEquiv hc geomGroup geomComm (fun _ _ _ => rfl)
    E (monodromy geomGroup geomComm nK b).val =
      AlgPoints.map σ.toAlgHom (E (monodromy geomGroup geomComm nK a).val) := by
  intro nK E
  let pr := pullback.fst f bmap
  let hpt : unitK ≫ pr = bmap ≫ unitF :=
    (baseChange_unit_point_fst G bmap (𝟙 _)).trans (congrArg (· ≫ unitF) (Category.id_comp bmap))
  let W := cover G hc n
  let Wbar := cover geomGroup geomComm nK
  let i : Wbar ≅ (FiniteEtale.pullback pr).obj W :=
    G.unitMultiplicationCoverBaseChangeIso hc bmap n.val n.property nK.property
  let z := unit geomGroup geomComm nK
  let τ (v : (fiber unitK).obj Wbar) : (fiber (bmap ≫ unitF)).obj W :=
    pointedPullbackFiberPoint pr unitK (bmap ≫ unitF) hpt W ((fiber unitK).map i.hom v)
  have hi : i.hom.left ≫ pullback.fst W.hom pr = pr :=
    (G.isPullback_baseChange_schemeNsmul bmap n.val).flip.isoPullback_hom_fst
  have hτ (v : (fiber unitK).obj Wbar) :
      (fiberObjEquivHom (bmap ≫ unitF) W (τ v)).left =
        (fiberObjEquivHom unitK Wbar v).left ≫ pr := by
    have hn : (fiberObjEquivHom unitK ((FiniteEtale.pullback pr).obj W)
        ((fiber unitK).map i.hom v)).left = (fiberObjEquivHom unitK Wbar v).left ≫ i.hom.left :=
      (congrArg (fun w : Over.mk unitK ⟶ ((FiniteEtale.pullback pr).obj W).toComma => w.left)
        (fiberObjEquivHom_naturality unitK i.hom v)).symm
    exact (pointedPullbackFiberPoint_left pr unitK (bmap ≫ unitF) hpt W _).trans
      ((congrArg (· ≫ pullback.fst W.hom pr) hn).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hi)))
  have hz : (fiberObjEquivHom (bmap ≫ unitF) W (τ z)).left = bmap ≫ unitF := by
    have hzero : (fiberObjEquivHom unitK Wbar z).left = unitK := by
      let Wn := cover geomGroup geomComm nK
      let e := fiberObjEquivHom unitK Wn
      let u₀ : Over.mk unitK ⟶ Wn.toComma :=
        Over.homMk unitK (RelativeGroupLaw.unit_comp_schemeNsmul geomGroup (nK.val : ℕ))
      have hu : unit geomGroup geomComm nK = e.symm u₀ :=
        unit_eq_liftedPoint geomGroup geomComm nK
      change (e (unit geomGroup geomComm nK)).left = u₀.left
      exact (congrArg (fun v => (e v).left) hu).trans
        (congrArg (fun w => w.left) (e.apply_symm_apply u₀))
    exact (hτ z).trans ((congrArg (· ≫ pr) hzero).trans hpt)
  have hsmul (d : π₁ᵉᵗ(unitK)) : τ (d • z) = unitGeomToBase G d • τ z := by
    have hnat := mulAction_naturality (fiber unitK) d i.hom z
    change pointedPullbackFiberPoint pr unitK (bmap ≫ unitF) hpt W
        ((fiber unitK).map i.hom (d • z)) = _
    rw [← hnat]
    exact pointedPullbackFiberPoint_smul pr unitK (bmap ≫ unitF) hpt W
      ((fiber unitK).map i.hom z) d
  have hw := rationalPoint_conjugate_eval unitF W (τ z) unitF hz σ
    (unitGeomToBase G a) (unitGeomToBase G b) h
  rw [← hsmul, ← hsmul] at hw
  have hmon (d : π₁ᵉᵗ(unitK)) :
      (AlgPoints.toPoint (E (monodromy geomGroup geomComm nK d).val)).val =
        (fiberObjEquivHom (bmap ≫ unitF) W (τ (d • z))).left := by
    have hp := G.algPointsBaseChangeEquiv_toPoint hc geomGroup geomComm
      (fun _ _ _ => rfl) (monodromy geomGroup geomComm nK d).val
    exact hp.trans ((congrArg (· ≫ pr)
      (fiberEquivTorsion_toPoint geomGroup geomComm nK (d • z))).trans (hτ (d • z)).symm)
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  rw [AlgPoints.toPoint_map_coe]
  exact (hmon b).trans (hw.trans (congrArg (_ ≫ ·) (hmon a).symm))

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
