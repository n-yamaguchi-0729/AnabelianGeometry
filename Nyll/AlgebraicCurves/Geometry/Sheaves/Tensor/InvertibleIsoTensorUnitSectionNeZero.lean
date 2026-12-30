/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Irreducible
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnUniqueIhomEvalEq
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.Sections.SectionsGluing
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import StacksFrontier.AlgebraicGeometry.SheafDescent.Basic

/-! # Trivializing a line bundle by a nonzero dual pairing -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules}

/-- On an integral scheme a nonzero section of a line bundle stays nonzero
on every nonempty open. Check vanishing in Stacks coordinates on a cover. -/
private theorem nonzero_on_open [IsIntegral X] (hL : IsInvertible L)
    {s : Γ(L, ⊤)} (hs : s ≠ 0) (U : X.Opens) {x : X} (hx : x ∈ U) :
    L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s ≠ 0 := by
  intro hu
  choose V p hy hp using hL.exists_isFrameOn
  have cover : ⊤ ≤ ⨆ y : X, V y := fun y _ => Opens.mem_iSup.mpr ⟨y, hy y⟩
  apply hs
  apply (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible L V ⊤ (fun _ => le_top) cover).1
  intro y
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter U.isOpen (V y).isOpen ⟨x, hx⟩ ⟨y, hy y⟩
  have : Nonempty (U ⊓ V y : X.Opens) := ⟨⟨z, hz⟩⟩
  let t := (hp y).toTrivialization (W := V y) le_rfl le_rfl
  let i := homOfLE (inf_le_right : U ⊓ V y ≤ V y)
  let v := L.presheaf.map (homOfLE (le_top : V y ≤ ⊤)).op s
  have zero : L.presheaf.map i.op v = 0 := by
    let j := homOfLE (inf_le_left : U ⊓ V y ≤ U)
    have eq : L.presheaf.map i.op v =
        L.presheaf.map j.op (L.presheaf.map (homOfLE le_top).op s) :=
      (L.val.map_comp_apply (homOfLE le_top).op i.op s).symm.trans
        (L.val.map_comp_apply (homOfLE le_top).op j.op s)
    rw [eq, hu, map_zero]
  rw [map_zero]
  apply (t.θ (V y) (𝟙 _)).injective
  apply map_injective_of_isIntegral X i
  exact (t.θ_naturality (𝟙 _) i v).symm.trans
    ((congrArg (t.θ _ (i ≫ 𝟙 _)) (zero.trans (map_zero (L.presheaf.map i.op).hom).symm)).trans
      (t.θ_naturality (𝟙 _) i 0))

/-- Restricting evaluation commutes with writing the first argument in coordinates. -/
private theorem pairing_coordinate {s : Γ(L, ⊤)} (d : Γ(tensorDual L, ⊤))
    {V : X.Opens} {p : Γ(L, V)} {a : Γ(X, V)}
    (ha : a • p = L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) :
    X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (show Γ(X, ⊤) from ihomEval L (𝟙_ X.Modules) ⊤ s d) =
      a * (show Γ(X, V) from ihomEval L (𝟙_ X.Modules) V p
        ((tensorDual L).presheaf.map (homOfLE le_top).op d)) := by
  have h := map_ihomEval (N := 𝟙_ X.Modules) (homOfLE (le_top : V ≤ ⊤)) s d
  rw [← ha, ihomEval_smul_left] at h
  exact h

theorem IsInvertible.nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero
    {Y : Scheme.{u}} [IsIntegral Y] (hunit : ∀ t : Γ(Y, ⊤), t ≠ 0 → IsUnit t)
    (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hs : ∃ s : Γ(P, ⊤), s ≠ 0) (hs' : ∃ s' : Γ(Scheme.Modules.tensorDual P, ⊤), s' ≠ 0) :
    Nonempty (P ≅ 𝟙_ Y.Modules) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨d, hd⟩ := hs'
  let a : Γ(Y, ⊤) := ihomEval P (𝟙_ Y.Modules) ⊤ s d
  choose U p hx hp using hP.exists_isFrameOn
  have cover : ⊤ ≤ ⨆ x : Y, U x := fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  have unit : IsUnit a := by
    apply hunit
    intro hzero
    apply hd
    apply (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible (tensorDual P) U ⊤
      (fun _ => le_top) cover).1
    intro x
    have : Nonempty (U x) := ⟨⟨x, hx x⟩⟩
    let i := homOfLE (le_top : U x ≤ ⊤)
    obtain ⟨b, hb⟩ := (hp x le_rfl le_rfl).2 (P.presheaf.map i.op s)
    change b • P.presheaf.map (𝟙 _) (p x) = _ at hb
    rw [P.presheaf.map_id, CategoryTheory.id_apply] at hb
    have bn : b ≠ 0 := by
      intro h
      exact nonzero_on_open hP hs (U x) (hx x) (hb.symm.trans (by rw [h, zero_smul]))
    have hz := (pairing_coordinate (s := s) (p := p x) d hb).symm.trans
      ((congrArg (Y.presheaf.map i.op) hzero).trans (map_zero (Y.presheaf.map i.op).hom))
    rw [map_zero]
    exact ((hp x).existsUnique_ihomEval_eq (Q := 𝟙_ Y.Modules) 0).unique
      ((mul_eq_zero.mp hz).resolve_left bn) (ihomEval_zero_right _ _)
  have frame : IsFrameOn s ⊤ := by
    refine (IsFrameOn.of_iSup (s := s) U ?_).mono cover
    intro x W hW j
    let i := homOfLE hW
    let f := P.presheaf.map (homOfLE j).op (p x)
    obtain ⟨b, hb⟩ := (hp x j j).2 (P.presheaf.map i.op s)
    change b • f = _ at hb
    have factor := pairing_coordinate (s := s) (p := f) d hb
    have prodUnit : IsUnit (Y.presheaf.map i.op a) := unit.map (Y.presheaf.map i.op).hom
    change IsUnit (Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      (show Γ(Y, ⊤) from ihomEval P (𝟙_ Y.Modules) ⊤ s d)) at prodUnit
    rw [factor] at prodUnit
    have hu : IsUnit b := isUnit_of_mul_isUnit_left prodUnit
    have eq : (fun c : Γ(Y, W) => c • P.presheaf.map i.op s) =
        (fun c : Γ(Y, W) => c • f) ∘ (fun c : Γ(Y, W) => c * b) := by
      funext c
      rw [← hb, Function.comp_apply, mul_smul]
    rw [eq]
    exact (hp x j j).comp (IsUnit.isUnit_iff_mulRight_bijective.mp hu)
  let φ : 𝟙_ Y.Modules ⟶ P := unitHomEquivTop P s
  have : IsIso φ := by
    apply Hom.isIso_iff_isIso_app.mpr
    intro W
    rw [ConcreteCategory.isIso_iff_bijective]
    exact frame (W := W) le_top le_top
  exact ⟨(asIso φ).symm⟩

end AlgebraicGeometry.Scheme.Modules
