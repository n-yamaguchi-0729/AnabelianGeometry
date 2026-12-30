/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import StacksFrontier.Topology.Sheaves.OpenImmersion.ModuleRestriction
public import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.LocalMorphisms
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnSheafificationAdjunctionUnitIotaMulti
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeGradedModuleFlat.CoefficientsExact

/-! # Local properties of exterior powers

The restricted presheaf and the exterior power of the restriction
have the same sections on each image open. On a coordinate module
the standard family gives a global determinant frame. Above the
number of coordinates even the presheaf exterior power vanishes.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules
  (freeIsoPiPow)
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (nonempty_iso_unit_of_isFrameOn_top)

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Forget restriction of scalars along the identity. -/
def removeIdentity {C : Type u} [Category.{u} C] (R : Cᵒᵖ ⥤ RingCat.{u})
    (M : _root_.PresheafOfModules.{u} R) :
    (_root_.PresheafOfModules.restrictScalars (𝟙 R)).obj M ≅ M := by
  refine _root_.PresheafOfModules.isoMk (fun _ => Iso.refl _) ?_
  intro A B f
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun _ => rfl

/-- Exterior powers commute with precomposition of module presheaves. -/
def restrictPower {C D : Type u} [Category.{u} C] [Category.{u} D]
    (n : ℕ) (F : D ⥤ C) (R : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : _root_.PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) :
    let r := _root_.PresheafOfModules.pushforward₀OfCommRingCat.{u} F R
    r.obj (_root_.PresheafOfModules.exteriorPower (R := R) n M) ≅
      _root_.PresheafOfModules.exteriorPower (R := F.op ⋙ R) n (r.obj M) := by
  intro r
  exact eqToIso (by
    dsimp only [r, _root_.PresheafOfModules.pushforward₀OfCommRingCat,
      _root_.PresheafOfModules.pushforward₀, _root_.PresheafOfModules.pushforward₀Obj,
      _root_.PresheafOfModules.exteriorPower, _root_.PresheafOfModules.extPow,
      _root_.PresheafOfModules.ofPresheaf, _root_.PresheafOfModules.extPowAb]
    rfl)

/-- Restriction on an open commutes with the sectionwise exterior power. -/
def restrictExterior (n : ℕ) (U : X.Opens) (M : X.Modules) :
    let r := OpenImmersionSheaves.restrictPresheafOfModules.{u}
      U.ι.base U.ι.isOpenEmbedding X.ringCatSheaf.obj
    r.obj ((presheafExteriorPower X n).obj M.val) ≅
      (presheafExteriorPower U.toScheme n).obj (r.obj M.val) := by
  intro r
  let P := (presheafExteriorPower X n).obj M.val
  let r₀ := _root_.PresheafOfModules.pushforward₀OfCommRingCat.{u}
    U.ι.isOpenEmbedding.functor X.sheaf.obj
  exact removeIdentity _ (r₀.obj P) ≪≫
    restrictPower n U.ι.isOpenEmbedding.functor X.sheaf.obj M.val ≪≫
    (presheafExteriorPower U.toScheme n).mapIso (removeIdentity _ (r₀.obj M.val)).symm

/-- Pulling back a sheafified presheaf to an open amounts to restricting first. -/
def pullbackSheafifyOpen (U : X.Opens) (P : X.PresheafOfModules) :
    let r := OpenImmersionSheaves.restrictPresheafOfModules.{u}
      U.ι.base U.ι.isOpenEmbedding X.ringCatSheaf.obj
    (pullback U.ι).obj ((sheafify X).obj P) ≅ (sheafify U.toScheme).obj (r.obj P) := by
  intro r
  let : (_root_.PresheafOfModules.pushforward.{u} U.ι.toRingCatSheafHom.hom).IsRightAdjoint :=
    (OpenImmersionSheaves.restrictPresheafOfModulesAdjunction.{u}
      U.ι.base U.ι.isOpenEmbedding X.ringCatSheaf.obj).isRightAdjoint
  let pre : _root_.PresheafOfModules.pullback.{u} U.ι.toRingCatSheafHom.hom ≅ r :=
    (OpenImmersionSheaves.restrictPresheafOfModulesIsoPullback.{u}
      U.ι.base U.ι.isOpenEmbedding X.ringCatSheaf.obj).symm
  exact (SheafOfModules.sheafificationCompPullback U.ι.toRingCatSheafHom).app P ≪≫
    (sheafify U.toScheme).mapIso (pre.app P)

/-- Underlying presheaf of a module pulled back along an open inclusion. -/
def restrictedPresheafIso (U : X.Opens) (M : X.Modules) :
    let r := OpenImmersionSheaves.restrictPresheafOfModules.{u}
      U.ι.base U.ι.isOpenEmbedding X.ringCatSheaf.obj
    r.obj M.val ≅ ((pullback U.ι).obj M).val := by
  intro r
  let e : (Stacks.SheafOfModules.restrictSheafOfModules.{u}
      U.ι.isOpenEmbedding X.ringCatSheaf).obj M ≅ (pullback U.ι).obj M :=
    (OpenImmersionSheaves.restrictSheafOfModulesIsoPullback.{u}
      U.ι.isOpenEmbedding X.ringCatSheaf).app M
  exact (toPresheafOfModules U.toScheme).mapIso e

/-- Compare exterior powers after passage from the presheaf reflector to pullback. -/
def pullbackExteriorPowerIso (n : ℕ) (U : X.Opens) (M : X.Modules) :
    (pullback U.ι).obj ((sheafifiedExteriorPower X n).obj M) ≅
      (sheafifiedExteriorPower U.toScheme n).obj ((pullback U.ι).obj M) := by
  change (pullback U.ι).obj ((sheafify X).obj ((presheafExteriorPower X n).obj M.val)) ≅
    (sheafify U.toScheme).obj ((presheafExteriorPower U.toScheme n).obj
      ((pullback U.ι).obj M).val)
  exact pullbackSheafifyOpen U ((presheafExteriorPower X n).obj M.val) ≪≫
    (sheafify U.toScheme).mapIso (restrictExterior n U M ≪≫
      (presheafExteriorPower U.toScheme n).mapIso (restrictedPresheafIso U M))

private theorem coordinateDeterminant (X : Scheme.{u}) (n : ℕ) :
    Nonempty (det n (piPow X n) ≅ 𝟙_ X.Modules) := by
  let basis (W : X.Opens) : Module.Basis (Fin n) Γ(X, W) Γ(piPow X n, W) :=
    Pi.basisFun Γ(X, W) (Fin n)
  have compatible (W : X.Opens) (h : W ≤ ⊤) :
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(piPow X n, W),
        ∀ i, b i = (piPow X n).presheaf.map (homOfLE h).op (basis ⊤ i) :=
    ⟨basis W, fun i =>
      (Scheme_Modules_IsLocallyFreeOfRank_exists_basis.PresheafOfModules.piPow_map_basisFun
        X.sheaf.obj n (homOfLE h).op i).symm⟩
  exact nonempty_iso_unit_of_isFrameOn_top (N := det n (piPow X n)) _
    (isFrameOn_sheafificationAdjunction_unit_iotaMulti (M := piPow X n) (basis ⊤) compatible)

theorem nonempty_exteriorPower_free_iso_unit (X : Scheme.{u}) (n : ℕ) :
    Nonempty ((sheafifiedExteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf) :=
  (coordinateDeterminant X n).map fun e =>
    (sheafifiedExteriorPower X n).mapIso (freeIsoPiPow X n) ≪≫ e

private theorem coordinateZero (X : Scheme.{u}) {n m : ℕ} (h : n < m) :
    IsZero ((sheafifiedExteriorPower X m).obj (piPow X n)) := by
  let A := (presheafExteriorPower X m).obj (piPow X n).val
  have zero : IsZero A := by
    refine SheafOfModules.isZero_of_isZero_obj fun W => ?_
    let b := Pi.basisFun (X.sheaf.obj.obj W) (Fin n)
    have : Subsingleton (A.obj W) :=
      _root_.exteriorPower.subsingleton_of_span_eq_top_of_card_lt
        (R := X.sheaf.obj.obj W) b b.span_eq m (by simpa only [Nat.card_fin] using h)
    exact ModuleCat.isZero_of_subsingleton (A.obj W)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).homEquiv A
    ((sheafify X).obj A)).injective
  exact zero.eq_of_src _ _

theorem isZero_exteriorPower_of_isLocallyFreeOfRank
    {n m : ℕ} {M : X.Modules} (hM : IsLocallyFreeOfRank n M) (h : n < m) :
    IsZero ((sheafifiedExteriorPower X m).obj M) := by
  apply isZero_of_forall_exists_isZero_pullback_obj
  intro x
  obtain ⟨U, hx, ⟨model⟩⟩ := hM.exists_trivialization x
  let coords := model ≪≫ freeIsoPiPow U.toScheme n
  exact ⟨U, hx, (coordinateZero U.toScheme h).of_iso
    (pullbackExteriorPowerIso m U M ≪≫ (sheafifiedExteriorPower U.toScheme m).mapIso coords)⟩

end AlgebraicGeometry.Scheme.Modules
