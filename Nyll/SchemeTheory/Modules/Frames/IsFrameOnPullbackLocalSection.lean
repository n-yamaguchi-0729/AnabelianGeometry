/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Convert
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorUnitObjIsoHomAppPullbackLocalSectionUnitSection
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

import Nyll.SchemeTheory.Modules.Frames.PullbackFrame
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition

/-! # Pulling back frames of local sections

On the domain of the section we have a global section. Apply the
global-frame base change theorem there and compare the two sides of
the restriction square with the Stacks formula for the composite unit.
-/

@[expose] public section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection

namespace PicTanH

variable {X Y Z : Scheme.{u}}

private theorem openUnit (j : X ⟶ Y) [IsOpenImmersion j] (L : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L =
      (restrictAdjunction j).unit.app L ≫
      (Scheme.Modules.pushforward j).map ((restrictFunctorIsoPullback j).hom.app L) :=
  by
    unfold restrictFunctorIsoPullback
    rw [Adjunction.unit_leftAdjointUniq_hom_app]

theorem pullbackLocalSection_openImmersion (j : X ⟶ Y) [IsOpenImmersion j] (L : Y.Modules) (U :
  Y.Opens)
    (s : Γ(L, U)) :
    Scheme.Modules.pullbackLocalSection j s =
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app L).app (j ⁻¹ᵁ U)
        (((Scheme.Modules.restrictAdjunction j).unit.app L).app U s) :=
  by
    have eq := openUnit j L
    have h := congrArg (fun k => Scheme.Modules.Hom.app k U s) eq
    rw [Hom.comp_app, CategoryTheory.comp_apply] at h
    exact h

theorem pullbackComp_hom_app_app_pullbackLocalSection (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules) (U :
  Z.Opens)
    (s : Γ(L, U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app L).app (f ⁻¹ᵁ (g ⁻¹ᵁ U))
        (Scheme.Modules.pullbackLocalSection f (Scheme.Modules.pullbackLocalSection g s)) =
      Scheme.Modules.pullbackLocalSection (f ≫ g) s := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  let x := pullbackLocalSection (f ≫ g) s
  have inv : e.inv.app ((f ≫ g) ⁻¹ᵁ U) x =
      pullbackLocalSection f (pullbackLocalSection g s) :=
    ConcreteCategory.congr_hom (unit_app_comp_pullbackComp_inv f g L U) s
  have h := congrArg (fun k => Scheme.Modules.Hom.app k ((f ≫ g) ⁻¹ᵁ U) x) e.inv_hom_id
  rw [Hom.comp_app, CategoryTheory.comp_apply, inv] at h
  exact h

theorem isFrameOn_of_map {M : X.Modules} {U U' W : X.Opens} (h : U' ≤ U) (hW : W ≤ U') {t : Γ(M, U)}
    (ht : Scheme.Modules.IsFrameOn (M.presheaf.map (homOfLE h).op t) W) : Scheme.Modules.IsFrameOn
      t W := by
  intro A _ k
  have frame := ht (k.trans hW) k
  have restrict := M.presheaf_map_comp_apply (homOfLE h).op (homOfLE (k.trans hW)).op t
  rw [restrict] at frame
  exact frame

theorem bijective_smul_congr {M : Y.Modules} {U₀ W₁ W₂ : Y.Opens} (h : W₁ = W₂) (h₁ : W₁ ≤ U₀) (h₂
  : W₂ ≤ U₀)
    (r : Γ(M, U₀)) (hb : Function.Bijective fun g : Γ(Y, W₁) => g • M.presheaf.map (homOfLE h₁).op
      r) :
    Function.Bijective fun g : Γ(Y, W₂) => g • M.presheaf.map (homOfLE h₂).op r := by
  cases h
  exact hb

theorem isFrameOn_pullbackLocalSection_congr {f f' : X ⟶ Y} (h : f = f') {L : Y.Modules} {U V :
  Y.Opens}
    (s : Γ(L, U)) (hs : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f s) (f ⁻¹ᵁ
      V)) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f' s) (f' ⁻¹ᵁ V) := h ▸ hs

section

variable (j : X ⟶ Y) [IsOpenImmersion j] (L : Y.Modules)

theorem restrict_map_unit {U : Y.Opens} {W : X.Opens} (hW : W ≤ j ⁻¹ᵁ U) (s : Γ(L, U)) :
    (L.restrict j).presheaf.map (homOfLE hW).op
      (show Γ(L.restrict j, j ⁻¹ᵁ U) from ((Scheme.Modules.restrictAdjunction j).unit.app L).app U
        s) =
      (show Γ(L.restrict j, W) from
        L.presheaf.map (homOfLE ((j.image_mono hW).trans (j.image_preimage_le U))).op s) := by
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  exact L.presheaf_map_comp_apply (homOfLE (j.image_preimage_le U)).op
    (homOfLE (j.image_mono hW)).op s

/-- Scalar change through the ring isomorphism on an image open. -/
private theorem frameTest {U : Y.Opens} {W : X.Opens} (k : W ≤ j ⁻¹ᵁ U) (s : Γ(L, U)) :
    Function.Bijective (fun a : Γ(X, W) => a • (L.restrict j).presheaf.map (homOfLE k).op
      (show Γ(L.restrict j, j ⁻¹ᵁ U) from ((restrictAdjunction j).unit.app L).app U s)) ↔
    Function.Bijective (fun a : Γ(Y, j ''ᵁ W) => a • L.presheaf.map
      (homOfLE ((j.image_mono k).trans (j.image_preimage_le U))).op s) := by
  rw [restrict_map_unit]
  exact Function.Bijective.of_comp_iff
    (fun a : Γ(Y, j ''ᵁ W) => a • L.presheaf.map
      (homOfLE ((j.image_mono k).trans (j.image_preimage_le U))).op s)
    (ConcreteCategory.bijective_of_isIso (j.appIso W).inv)

theorem isFrameOn_restrict_unit {U V : Y.Opens} {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn
      (show Γ(L.restrict j, j ⁻¹ᵁ U) from ((Scheme.Modules.restrictAdjunction j).unit.app L).app U
        s) (j ⁻¹ᵁ V) :=
  fun _ i k => (frameTest j L i s).mpr
    (hs ((j.image_mono i).trans (j.image_preimage_le U))
      ((j.image_mono k).trans (j.image_preimage_le V)))

variable (M : Y.Modules)

theorem isFrameOn_of_restrict_unit {U₀ : Y.Opens} (r : Γ(M, U₀)) {W : X.Opens}
    (h : Scheme.Modules.IsFrameOn
      (show Γ(M.restrict j, j ⁻¹ᵁ U₀) from ((Scheme.Modules.restrictAdjunction j).unit.app M).app
        U₀ r) W) :
    Scheme.Modules.IsFrameOn r (j ''ᵁ W) := by
  intro A i k
  have sub : j ⁻¹ᵁ A ≤ W := (j.preimage_mono k).trans (j.preimage_image_eq W).le
  have frame := (frameTest j M (j.preimage_mono i) r).mp (h (j.preimage_mono i) sub)
  exact bijective_smul_congr
    (Stacks.AlgebraicGeometry.ModuleHomGlue.image_preimage_eq_self j (k.trans
      (j.image_mono le_top)))
    ((j.image_mono (j.preimage_mono i)).trans (j.image_preimage_le U₀)) i r frame

end

theorem iso_inv_hom_app_apply {M N : X.Modules} (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    e.inv.app U (e.hom.app U x) = x :=
  congrArg (fun k => Scheme.Modules.Hom.app k U x) e.hom_inv_id

theorem isFrameOn_of_map_iso {M N : X.Modules} (e : M ≅ N) {U V : X.Opens} {s : Γ(M, U)}
    (h : Scheme.Modules.IsFrameOn (e.hom.app U s) V) : Scheme.Modules.IsFrameOn s V :=
  by
    have inv := h.map_iso e.symm
    rw [Iso.symm_hom, iso_inv_hom_app_apply] at inv
    exact inv

theorem isFrameOn_pullbackLocalSection_congr' {f f' : X ⟶ Y} (h : f = f') {L : Y.Modules} {U :
  Y.Opens}
    {W : X.Opens} (s : Γ(L, U)) (hs : Scheme.Modules.IsFrameOn
      (Scheme.Modules.pullbackLocalSection f s) W) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f' s) W := h ▸ hs

private theorem onDomain {L : Y.Modules} {U : Y.Opens} {s : Γ(L, U)} (hs : IsFrameOn s U) :
    IsFrameOn (pullbackLocalSection U.ι s) (U.ι ⁻¹ᵁ U) := by
  rw [pullbackLocalSection_openImmersion]
  exact (isFrameOn_restrict_unit U.ι L hs).map_iso ((restrictFunctorIsoPullback U.ι).app L)

section

variable {L : Y.Modules} (U : Y.Opens) (s : Γ(L, U))

theorem exists_iso_of_isFrameOn_self (hs : Scheme.Modules.IsFrameOn s U) :
    ∃ e : (𝟙_ (U : Scheme.{u}).Modules) ≅ (Scheme.Modules.pullback U.ι).obj L,
      e.hom.app ⊤ (Scheme.Modules.unitSection ⊤) =
        ((Scheme.Modules.pullback U.ι).obj L).presheaf.map
          (homOfLE (show (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U
            by rw [Scheme.Opens.ι_preimage_self])).op
          (Scheme.Modules.pullbackLocalSection U.ι s) := by
  let N := (Scheme.Modules.pullback U.ι).obj L
  have all : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := (Scheme.Opens.ι_preimage_self U).ge
  let x := N.presheaf.map (homOfLE all).op (pullbackLocalSection U.ι s)
  have frame : IsFrameOn x ⊤ := ((onDomain hs).map (homOfLE all)).mono all
  let E := unitHomEquivTop N
  have iso : IsIso (E x) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    rw [ConcreteCategory.isIso_iff_bijective]
    exact frame (W := W) le_top le_top
  exact ⟨@asIso _ _ _ _ (E x) iso, E.symm_apply_apply x⟩

end

private theorem baseChangeTop (f : X ⟶ Y) {L : Y.Modules} {s : Γ(L, ⊤)}
    (hs : IsFrameOn s ⊤) : IsFrameOn (pullbackLocalSection f s) ⊤ :=
  fun W _ k => bijective_smul_unit_app_of_bijective_smul f L s (V := ⊤)
    (fun _ i => hs le_top i) W k

private theorem composite (f : X ⟶ Y) (g : Y ⟶ Z) {L : Z.Modules} {U : Z.Opens} (s : Γ(L, U)) :
    IsFrameOn (pullbackLocalSection f (pullbackLocalSection g s)) ⊤ ↔
    IsFrameOn (pullbackLocalSection (f ≫ g) s) ⊤ := by
  rw [← pullbackComp_hom_app_app_pullbackLocalSection f g L U s]
  let e := (Scheme.Modules.pullbackComp f g).app L
  exact ⟨fun h => h.map_iso e, fun h => isFrameOn_of_map_iso e h⟩

theorem isFrameOn_pullbackLocalSection_self (φ : X ⟶ Y) {L : Y.Modules} (U : Y.Opens) (s : Γ(L, U))
    (hs : Scheme.Modules.IsFrameOn s U) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ U) := by
  have all : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := (Scheme.Opens.ι_preimage_self U).ge
  have top := baseChangeTop (φ ∣_ U) (((onDomain hs).map (homOfLE all)).mono all)
  rw [← map_homOfLE_pullbackLocalSection] at top
  have first := (composite (φ ∣_ U) U.ι s).mp
    (isFrameOn_of_map ((φ ∣_ U).preimage_mono all) le_top top)
  have second := (composite (φ ⁻¹ᵁ U).ι φ s).mpr
    (isFrameOn_pullbackLocalSection_congr' (morphismRestrict_ι φ U) s first)
  rw [pullbackLocalSection_openImmersion] at second
  have restricted := isFrameOn_of_map_iso
    ((restrictFunctorIsoPullback (φ ⁻¹ᵁ U).ι).app _) second
  have result := isFrameOn_of_restrict_unit (φ ⁻¹ᵁ U).ι _ _ restricted
  rwa [Scheme.Opens.ι_image_top] at result

end PicTanH

theorem _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.pullbackLocalSection {X Y : Scheme.{u}}
  (φ : X ⟶ Y)
    {L : Y.Modules} {U V : Y.Opens} {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ V) := by
  let i := homOfLE (inf_le_right : V ⊓ U ≤ U)
  have small := PicTanH.isFrameOn_pullbackLocalSection_self φ (V ⊓ U) _
    ((hs.map i).mono inf_le_left)
  change IsFrameOn (Scheme.Modules.pullbackLocalSection φ (L := L) (U := V ⊓ U)
    (L.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op s)) _ at small
  rw [← map_homOfLE_pullbackLocalSection] at small
  exact IsFrameOn.of_inf (PicTanH.isFrameOn_of_map
    (φ.preimage_mono (inf_le_right : V ⊓ U ≤ U)) le_rfl small)

end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection

attribute [-instance]
  PresheafOfModules.PullbackMonoidal.pullback_monoidal
attribute [-instance]
  PresheafOfModules.PullbackMonoidal.isIso_δ
attribute [-instance]
  PresheafOfModules.pushforward_laxMonoidal
attribute [-instance]
  PresheafOfModules.PullbackMonoidal.isIso_η
attribute [-instance]
  PresheafOfModules.free_monoidal
attribute [-instance]
  PresheafOfModules.restrictScalars_laxMonoidal
attribute [-instance]
  PresheafOfModules.PullbackMonoidal.isIso_δ_gS
attribute [-instance]
  PresheafOfModules.pullback_oplaxMonoidal
open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
attribute [-instance]
  PresheafOfModules.pullback_monoidal'
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app
