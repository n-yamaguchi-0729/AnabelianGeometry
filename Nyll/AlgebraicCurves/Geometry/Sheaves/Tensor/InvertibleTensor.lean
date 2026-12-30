/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Invertible.Invertible

public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames

/-! # Local generators of products of invertible sheaves -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

/-- Restrict a trivialization to a smaller open. -/
noncomputable def trivializationOfLE
    {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (L : X.Modules)
    (e : (Modules.pullback U.ι).obj L ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf) :
    (Modules.pullback V.ι).obj L ≅ SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf :=
  let j := X.homOfLE h
  let a := (pullbackComp j U.ι).app L
  let b := (pullbackCongr (X.homOfLE_ι h)).app L
  (a ≪≫ b).symm ≪≫ (pullback j).mapIso e ≪≫ pullbackUnitIso j

theorem IsInvertible.commonFrames {X : Scheme.{u}} {L M : X.Modules}
    (hL : IsInvertible L) (hM : IsInvertible M) (x : X) :
    ∃ (W : X.Opens) (s : Γ(L, W)) (t : Γ(M, W)), x ∈ W ∧ IsFrameOn s W ∧ IsFrameOn t W := by
  obtain ⟨U, s, hx, hs⟩ := hL.exists_isFrameOn x
  obtain ⟨V, t, hy, ht⟩ := hM.exists_isFrameOn x
  have a : U ⊓ V ≤ U := inf_le_left
  have b : U ⊓ V ≤ V := inf_le_right
  exact ⟨U ⊓ V, _, _, ⟨hx, hy⟩, (hs.map (homOfLE a)).mono a, (ht.map (homOfLE b)).mono b⟩

theorem IsInvertible.tensor {X : Scheme.{u}} {L M : X.Modules}
    (hL : IsInvertible L) (hM : IsInvertible M) : IsInvertible (L ⊗ M) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨W, s, t, hx, hs, ht⟩ := hL.commonFrames hM x
  exact ⟨W, hx, (hs.tensorSections ht).nonempty_pullback_iso_unit W le_rfl le_rfl⟩

theorem IsInvertible.tensorPow {X : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertible L) (n : ℕ) : IsInvertible (L.tensorPow n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, s, hx, hs⟩ := hL.exists_isFrameOn x
  exact ⟨U, hx, (hs.tensorPowSection n).nonempty_pullback_iso_unit U le_rfl le_rfl⟩

end AlgebraicGeometry.Scheme.Modules
