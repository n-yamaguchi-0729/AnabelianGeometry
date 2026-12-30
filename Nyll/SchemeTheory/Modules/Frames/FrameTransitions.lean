/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnUniqueIhomEvalEq
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames

import Nyll.SchemeTheory.Modules.Frames.IsoAppEqIsFrameOn
import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Comparing frames on two charts

The comparison of two bundles with the same transition is constructed
by matching their frames. The triviality criterion is the special case
where the second bundle is the structure sheaf with two unit frames.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

section

universe u

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit

open FrameIso.AlgebraicGeometry.FrameTorsorGlue (frameEval theta ihomEval_theta
  isUnit_of_isFrameOn_smul)

namespace TwoChartCocycle

variable {X : Scheme.{u}}

/-- Restriction of module sections. -/
noncomputable abbrev res (M : X.Modules) {V W : X.Opens} (h : W ≤ V) : Γ(M, V) → Γ(M, W) :=
  LocalTrivialization.rM M h

/-- Restriction of functions. -/
noncomputable abbrev rO {V W : X.Opens} (h : W ≤ V) : Γ(X, V) → Γ(X, W) :=
  LocalTrivialization.rO h

theorem res_res (M : X.Modules) {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (y : Γ(M, V₁))
  :
    res M h₃₂ (res M h₂₁ y) = res M (h₃₂.trans h₂₁) y :=
  LocalTrivialization.rM_rM M h₂₁ h₃₂ y

theorem res_smul (M : X.Modules) {V W : X.Opens} (h : W ≤ V) (g : Γ(X, V)) (y : Γ(M, V)) :
    res M h (g • y) = rO h g • res M h y := M.map_smul (homOfLE h) g y

theorem map_le_refl (M : X.Modules) {V : X.Opens} (y : Γ(M, V)) :
    M.presheaf.map (homOfLE (le_refl V)).op y = y :=
  LocalTrivialization.rM_self M le_rfl y

theorem res_irrel (M : X.Modules) {V W : X.Opens} (h h' : W ≤ V) (y : Γ(M, V)) : res M h y = res M
  h' y := rfl

theorem isFrameOn_of_res {M : X.Modules} {T U : X.Opens} (hUT : U ≤ T) {s : Γ(M, T)}
    (h : IsFrameOn (res M hUT s) U) : IsFrameOn s U := by
  intro W _ i
  have hW := h i i
  change Function.Bijective (fun a : Γ(X, W) => a • res M i (res M hUT s)) at hW
  rw [res_res] at hW
  exact hW

theorem isFrameOn_unit_smul {M : X.Modules} {V : X.Opens} {s : Γ(M, V)} (hs : IsFrameOn s V)
    (g : Γ(X, V)) (hg : IsUnit g) : IsFrameOn (g • s) V := by
  intro W i j
  have unit : IsUnit (rO i g) := hg.map (X.presheaf.map (homOfLE i).op).hom
  have eq : (fun a : Γ(X, W) => a • res M i (g • s)) =
      (hs.parametrization i j) ∘ (fun a : Γ(X, W) => a * rO i g) := by
    funext a
    rw [res_smul, ← mul_smul]; rfl
  change Function.Bijective (fun a : Γ(X, W) => a • res M i (g • s))
  rw [eq]
  exact (hs.parametrization i j).bijective.comp (IsUnit.isUnit_iff_mulRight_bijective.mp unit)

theorem nonempty_iso_unit_of_isFrameOn_top {N : X.Modules} (s : Γ(N, ⊤)) (hs : IsFrameOn s ⊤) :
    Nonempty (N ≅ 𝟙_ X.Modules) := by
  let f : 𝟙_ X.Modules ⟶ N := unitHomEquivTop N s
  have : IsIso f := by
    apply Hom.isIso_iff_isIso_app.mpr
    intro W
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hs (W := W) le_top le_top
  exact ⟨(asIso f).symm⟩

/-- The cover indexed by the two Boolean values. -/
def U2 (U V : X.Opens) : Bool → X.Opens := fun b => cond b V U

theorem iSup_U2 (U V : X.Opens) : iSup (U2 U V) = U ⊔ V :=
  (iSup_bool_eq (f := U2 U V)).trans (sup_comm V U)

theorem res_tensorSections_eq_mul_smul {L L' : X.Modules} {U V : X.Opens}
    (sU : Γ(L, U)) (sV : Γ(L, V)) (sU' : Γ(L', U)) (sV' : Γ(L', V)) (t t' : Γ(X, U ⊓ V))
    (ht : res L inf_le_left sU = t • res L inf_le_right sV)
    (ht' : res L' inf_le_left sU' = t' • res L' inf_le_right sV') :
    res (L ⊗ L') (inf_le_left : U ⊓ V ≤ U) (tensorSections sU sU') =
      (t * t') • res (L ⊗ L') (inf_le_right : U ⊓ V ≤ V) (tensorSections sV sV') := by
  simp only [res, LocalTrivialization.rM] at ht ht' ⊢
  rw [map_tensorSections, map_tensorSections, ht, ht', tensorSections_smul_pair]

/-- Unit-module frames are precisely the units in the ring of functions. -/
private theorem unitFrame {U : X.Opens} (a : Γ(X, U)) :
    IsFrameOn (M := 𝟙_ X.Modules) (U := U) a U ↔ IsUnit a := by
  have base := isFrameOn_unitSection (X := X) (U := U) U
  have eq : a • unitSection U = (show Γ(𝟙_ X.Modules, U) from a) := smul_unitSection a
  constructor
  · intro h
    exact isUnit_of_isFrameOn_smul base (u := a) (by rw [eq]; exact h)
  · intro h
    have frame := isFrameOn_unit_smul base a h
    rw [eq] at frame
    exact frame

theorem exists_units_of_nonempty_iso_unit {L : X.Modules} {U V : X.Opens}
    {sU : Γ(L, U)} {sV : Γ(L, V)} (hsU : IsFrameOn sU U) (hsV : IsFrameOn sV V) (t : Γ(X, U ⊓ V))
    (ht : res L inf_le_left sU = t • res L inf_le_right sV) (e : L ≅ 𝟙_ X.Modules) :
    ∃ (a : Γ(X, U)) (b : Γ(X, V)), IsUnit a ∧ IsUnit b ∧
      rO (inf_le_left : U ⊓ V ≤ U) a = t * rO (inf_le_right : U ⊓ V ≤ V) b := by
  let a : Γ(X, U) := e.hom.app U sU
  let b : Γ(X, V) := e.hom.app V sV
  refine ⟨a, b, (unitFrame a).mp (hsU.map_iso e), (unitFrame b).mp (hsV.map_iso e), ?_⟩
  have natural (W : X.Opens) (i : U ⊓ V ≤ W) (s : Γ(L, W)) :
      e.hom.app (U ⊓ V) (res L i s) = rO i (e.hom.app W s) :=
    PresheafOfModules.naturality_apply e.hom.val (homOfLE i).op s
  refine (natural U inf_le_left sU).symm.trans ?_
  rw [ht, e.hom.app_smul, natural V inf_le_right sV]; rfl

/-- Compare the two chart maps on every common subopen. -/
private theorem glueComparison {L L' : X.Modules} (W : Bool → X.Opens)
    (cover : iSup W = ⊤) (s : ∀ i, Γ(L, W i)) (s' : ∀ i, Γ(L', W i))
    (hs : ∀ i, IsFrameOn (s i) (W i)) (hs' : ∀ i, IsFrameOn (s' i) (W i))
    (t : Γ(X, W false ⊓ W true))
    (ht : res L inf_le_left (s false) = t • res L inf_le_right (s true))
    (ht' : res L' inf_le_left (s' false) = t • res L' inf_le_right (s' true)) :
    Nonempty (L ≅ L') := by
  let H := (ihom L).obj L'
  let d (i : Bool) : Γ(H, W i) := theta (s i) (hs i) (s' i)
  let D := W false ⊓ W true
  have onChart (i : Bool) (h : D ≤ W i) :
      ihomEval L L' D (res L h (s i)) (res H h (d i)) = res L' h (s' i) :=
    (map_ihomEval (homOfLE h) (s i) (d i)).symm.trans
      (congrArg (res L' h) (ihomEval_theta (s i) (hs i) (s' i)))
  have same : res H (inf_le_left : D ≤ W false) (d false) = res H inf_le_right (d true) := by
    have frame := ((hs false).map (homOfLE (inf_le_left : D ≤ W false))).mono
      (inf_le_left : D ≤ W false)
    apply (frameEval _ frame L').injective
    change ihomEval L L' D (res L inf_le_left (s false)) (res H inf_le_left (d false)) =
      ihomEval L L' D (res L inf_le_left (s false)) (res H inf_le_right (d true))
    rw [onChart false inf_le_left, ht, ht', ihomEval_smul_left, onChart true inf_le_right]
  have compatible : TopCat.Presheaf.IsCompatible H.presheaf W d := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact same
    · have swap := congrArg (res H (inf_comm (W true) (W false)).le) same.symm
      rw [res_res, res_res] at swap
      exact swap
    · rfl
  let F : TopCat.Sheaf Ab X.carrier := ⟨H.presheaf, H.isSheaf⟩
  obtain ⟨m, hm, _⟩ := F.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top)
    cover.ge d compatible
  let f := ihomGlobalSectionsEquiv L L' m
  have : IsIso f := by
    apply isIso_of_isFrameOn_of_iSup_eq_top f W cover s s' hs hs'
    intro i
    exact (ihomGlobalSectionsEquiv_app_apply (M := L) (N := L') m (W i) (s i)).trans
      ((congrArg (ihomEval L L' (W i) (s i)) (hm i)).trans (ihomEval_theta (s i) (hs i) (s' i)))
  exact ⟨asIso f⟩

theorem nonempty_iso_of_same_transition {L L' : X.Modules} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    {sU : Γ(L, U)} {sV : Γ(L, V)} (hsU : IsFrameOn sU U) (hsV : IsFrameOn sV V)
    {sU' : Γ(L', U)} {sV' : Γ(L', V)} (hsU' : IsFrameOn sU' U) (hsV' : IsFrameOn sV' V)
    (t : Γ(X, U ⊓ V))
    (ht : res L inf_le_left sU = t • res L inf_le_right sV)
    (ht' : res L' inf_le_left sU' = t • res L' inf_le_right sV') :
    Nonempty (L ≅ L') := by
  let s : ∀ i, Γ(L, U2 U V i) := fun i => match i with | false => sU | true => sV
  let d : ∀ i, Γ(L', U2 U V i) := fun i => match i with | false => sU' | true => sV'
  refine glueComparison (U2 U V) ((iSup_U2 U V).trans hUV) s d ?_ ?_ t ht ht'
  · intro i
    cases i
    · exact hsU
    · exact hsV
  · intro i
    cases i
    · exact hsU'
    · exact hsV'

theorem nonempty_iso_unit_of_units {L : X.Modules} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    {sU : Γ(L, U)} {sV : Γ(L, V)} (hsU : IsFrameOn sU U) (hsV : IsFrameOn sV V) (t : Γ(X, U ⊓ V))
    (ht : res L inf_le_left sU = t • res L inf_le_right sV)
    (a : Γ(X, U)) (b : Γ(X, V)) (ha : IsUnit a) (hb : IsUnit b)
    (hab : rO (inf_le_left : U ⊓ V ≤ U) a = t * rO (inf_le_right : U ⊓ V ≤ V) b) :
    Nonempty (L ≅ 𝟙_ X.Modules) :=
  nonempty_iso_of_same_transition hUV hsU hsV ((unitFrame a).mpr ha) ((unitFrame b).mpr hb)
    t ht hab

end TwoChartCocycle

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.exists_isUnit_map_eq_mul_of_iso_tensorUnit
    {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    {sU : Γ(L, U)} {sV : Γ(L, V)} (hsU : Scheme.Modules.IsFrameOn sU U) (hsV :
      Scheme.Modules.IsFrameOn sV V)
    (t : Γ(X, U ⊓ V))
    (ht : L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op sU =
      t • L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op sV) (e : L ≅ 𝟙_ X.Modules) :
    ∃ (a : Γ(X, U)) (b : Γ(X, V)), IsUnit a ∧ IsUnit b ∧
      X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
        t * X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b :=
  TwoChartCocycle.exists_units_of_nonempty_iso_unit hsU hsV t ht e
end Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit
end AlgebraicCurves.Geometry.Sheaves.Proofs
end

section IsFrameOn_nonempty_iso_tensorUnit_of_map_eq_mul

universe u

open AlgebraicCurves.Geometry.Sheaves.Proofs in
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle in
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.nonempty_iso_tensorUnit_of_map_eq_mul
    {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    {sU : Γ(L, U)} {sV : Γ(L, V)} (hsU : Scheme.Modules.IsFrameOn sU U) (hsV :
      Scheme.Modules.IsFrameOn sV V)
    (t : Γ(X, U ⊓ V))
    (ht : L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op sU =
      t • L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op sV)
    (a : Γ(X, U)) (b : Γ(X, V)) (ha : IsUnit a) (hb : IsUnit b)
    (hab : X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      t * X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    Nonempty (L ≅ 𝟙_ X.Modules) :=
  nonempty_iso_unit_of_units
    hUV hsU hsV t ht a b ha hb hab

end IsFrameOn_nonempty_iso_tensorUnit_of_map_eq_mul

section IsFrameOn_nonempty_iso_of_map_eq_smul_of_map_eq_smul

universe u

open AlgebraicCurves.Geometry.Sheaves.Proofs in
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle in
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.nonempty_iso_of_map_eq_smul_of_map_eq_smul
    {X : Scheme.{u}} {L L' : X.Modules} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    {sU : Γ(L, U)} {sV : Γ(L, V)} (hsU : Scheme.Modules.IsFrameOn sU U) (hsV :
      Scheme.Modules.IsFrameOn sV V)
    {sU' : Γ(L', U)} {sV' : Γ(L', V)} (hsU' : Scheme.Modules.IsFrameOn sU' U) (hsV' :
      Scheme.Modules.IsFrameOn sV' V)
    (t : Γ(X, U ⊓ V))
    (ht : L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op sU =
      t • L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op sV)
    (ht' : L'.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op sU' =
      t • L'.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op sV') :
    Nonempty (L ≅ L') :=
  nonempty_iso_of_same_transition
    hUV hsU hsV hsU' hsV' t ht ht'

end IsFrameOn_nonempty_iso_of_map_eq_smul_of_map_eq_smul
