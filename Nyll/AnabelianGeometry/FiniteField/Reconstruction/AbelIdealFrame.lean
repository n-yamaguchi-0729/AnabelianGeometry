/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.SchemeTheory.Sheaves.IdealModuleLocalGenerators
public import Nyll.SchemeTheory.Sheaves.IdealModuleRationalComparison

/-! # Prescribed affine generators of an invertible ideal give actual frames -/

public section

open CategoryTheory TopologicalSpace
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (map_le_refl isFrameOn_of_res isFrameOn_unit_smul)

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Modules

universe u

variable {X : Scheme.{u}} {I : X.IdealSheafData}

private theorem frame_of_generator {M : X.Modules} {U : X.Opens} {t s : Γ(M, U)}
    (ht : IsFrameOn t U) (h : ∀ z : Γ(M, U), ∃ r : Γ(X, U), z = r • s) :
    IsFrameOn s U := by
  have e := ht (le_refl U) (le_refl U)
  rw [map_le_refl] at e
  obtain ⟨r, hr⟩ := h t
  obtain ⟨q, hq⟩ := e.2 s
  change q • t = s at hq
  have hq' : IsUnit q := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨r, e.1 ?_⟩
    change (q * r) • t = (1 : Γ(X, U)) • t
    rw [mul_comm, mul_smul, hq, ← hr, one_smul]
  rw [← hq]
  exact isFrameOn_unit_smul ht q hq'

private theorem frame_on_subopen (U W : X.affineOpens) (i : W.val ≤ U.val)
    (s : Γ(I.module, U.val))
    (he : I.ideal U = Ideal.span {show Γ(X, U.val) from I.moduleι.app U.val s})
    {t : Γ(I.module, W.val)} (ht : IsFrameOn t W.val) : IsFrameOn s W.val := by
  apply isFrameOn_of_res i
  apply frame_of_generator ht
  apply I.exists_smul_of_span_moduleIota W (I.module.presheaf.map (homOfLE i).op s)
  rw [← I.map_ideal (U := W) (V := U) i, he, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z : Γ(X, W.val) => Ideal.span {z}) (I.moduleIota_app_restrict i s).symm

private theorem frame_of_span (hI : Modules.IsInvertible I.module)
    (U : X.affineOpens) (s : Γ(I.module, U.val))
    (he : I.ideal U = Ideal.span {show Γ(X, U.val) from I.moduleι.app U.val s}) :
    IsFrameOn s U.val := by
  have cover (x : U.val) : ∃ W : X.Opens, x.val ∈ W ∧ IsFrameOn s W := by
    obtain ⟨V, t, hv, ht⟩ := hI.exists_isFrameOn x.val
    obtain ⟨W, hw, hx, i⟩ := exists_isAffineOpen_mem_and_subset
      (X := X) (U := V ⊓ U.val) (show x.val ∈ V ⊓ U.val from ⟨hv, x.property⟩)
    have j : W ≤ V := i.trans inf_le_left
    exact ⟨W, hx, frame_on_subopen U ⟨W, hw⟩ (i.trans inf_le_right) s he
      ((ht.map (homOfLE j)).mono j)⟩
  choose W hw hf using cover
  exact (IsFrameOn.of_iSup W hf).mono fun x hx =>
    Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hw ⟨x, hx⟩⟩

/-- A prescribed affine generator lifts to a frame of the ideal module. -/
theorem exists_frame_of_span (hI : Modules.IsInvertible I.module)
    (U : X.affineOpens) (g : Γ(X, U.val)) (he : I.ideal U = Ideal.span {g}) :
    ∃ s : Γ(I.module, U.val), IsFrameOn s U.val ∧
      (show Γ(X, U.val) from I.moduleι.app U.val s) = g := by
  have mem : g ∈ Set.range (I.moduleι.app U.val) := by
    rw [(I.range_moduleIota_app_and_injective U).1, he]
    exact Ideal.mem_span_singleton_self g
  obtain ⟨s, rfl⟩ := mem
  exact ⟨s, frame_of_span hI U s he, rfl⟩

end AlgebraicGeometry.Scheme.IdealSheafData
