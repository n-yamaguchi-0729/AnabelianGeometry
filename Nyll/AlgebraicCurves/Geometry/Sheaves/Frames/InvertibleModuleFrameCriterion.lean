/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.Invertible.Invertible

public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization

/-! A local frame criterion for invertibility. -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A frame cover gives a unit model on each member of the cover. -/
theorem isInvertible_of_frameCover {X : Scheme.{u}} {M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (cover : ⨆ i, U i = ⊤)
    (s : ∀ i, Γ(M, U i)) (basis : ∀ i, IsFrameOn (s i) (U i)) : IsInvertible M := by
  have localModel (i : ι) : HasUnitModel M (U i) :=
    (basis i).nonempty_pullback_iso_unit _ le_rfl le_rfl
  constructor
  intro x
  obtain ⟨i, hx⟩ := Opens.mem_iSup.mp
    (show x ∈ ⨆ i, U i from cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial))
  exact ⟨U i, hx, localModel i⟩

theorem isInvertible_iff_frames {X : Scheme.{u}} (M : X.Modules) :
    IsInvertible M ↔ ∀ x : X, ∃ (U : X.Opens) (s : Γ(M, U)), x ∈ U ∧ IsFrameOn s U := by
  refine ⟨fun inv => inv.exists_isFrameOn, fun pointwise => ?_⟩
  choose V t mem frame using pointwise
  exact isInvertible_of_frameCover V
    (top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩) t frame

theorem isInvertible_of_forall_exists_isFrameOn {X : Scheme.{u}} {M : X.Modules}
    (h : ∀ x : X, ∃ (U : X.Opens) (s : Γ(M, U)), x ∈ U ∧ IsFrameOn s U) :
    IsInvertible M :=
  (isInvertible_iff_frames M).mpr h

end AlgebraicGeometry.Scheme.Modules
