/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnUniqueIhomEvalEq
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.InternalHomSheaf
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Invertible.Invertible

/-! # Evaluation against the dual of a line bundle

On a frame neighbourhood choose the unique local functional sending the
frame to one. These are frames of the categorical dual and evaluation
takes the corresponding tensor frames to the unit section.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.dual {X : Scheme.{u}} {L : X.Modules} (hL : IsInvertible L) :
    IsInvertible (Modules.tensorDual L) ∧ Nonempty (L ⊗ Modules.tensorDual L ≅ 𝟙_ X.Modules) := by
  choose U p hx hp using hL.exists_isFrameOn
  have pair (x : X) : ∃ d : Γ(Modules.tensorDual L, U x),
      ihomEval L (𝟙_ X.Modules) (U x) (p x) d = unitSection (U x) :=
    ((hp x).existsUnique_ihomEval_eq (unitSection (U x))).exists
  choose d hd using pair
  have basis (x : X) : IsFrameOn (d x) (U x) := by
    apply IsFrameOn.ihom_of_eval (Q := 𝟙_ X.Modules) (θ := d x) (hp x)
    rw [hd x]
    exact isFrameOn_unitSection _
  constructor
  · exact ⟨fun x => ⟨U x, hx x, (basis x).nonempty_pullback_iso_unit (U x) le_rfl le_rfl⟩⟩
  · have cover : ⨆ x : X, U x = ⊤ :=
      top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
    let ev : L ⊗ Modules.tensorDual L ⟶ 𝟙_ X.Modules := (ihom.ev L).app (𝟙_ X.Modules)
    have hev : IsIso ev := isIso_of_isFrameOn_of_iSup_eq_top ev U cover
      (fun x => tensorSections (p x) (d x)) (fun x => unitSection (U x))
      (fun x => (hp x).tensorSections (basis x)) (fun _ => isFrameOn_unitSection _)
      (fun x => (ihom_ev_app_tensorSections (N := 𝟙_ X.Modules) (U x) (p x) (d x)).trans (hd x))
    exact ⟨asIso ev⟩

/-- The dual supplies a tensor inverse in the class of line bundles. -/
theorem IsInvertible.exists_tensor_inverse {X : Scheme.{u}} {L : X.Modules} (hL : IsInvertible L) :
    ∃ M : X.Modules, IsInvertible M ∧ Nonempty (L ⊗ M ≅ 𝟙_ X.Modules) :=
  ⟨Modules.tensorDual L, hL.dual⟩

end AlgebraicGeometry.Scheme.Modules

namespace PresheafOfModules.PullbackMonoidal

attribute [-instance]
  pullback_monoidal
  isIso_δ

end PresheafOfModules.PullbackMonoidal

namespace PresheafOfModules

attribute [-instance]
  pushforward_laxMonoidal

end PresheafOfModules

namespace PresheafOfModules.PullbackMonoidal

attribute [-instance]
  isIso_η

end PresheafOfModules.PullbackMonoidal

namespace PresheafOfModules

attribute [-instance]
  free_monoidal
  restrictScalars_laxMonoidal

end PresheafOfModules

namespace PresheafOfModules.PullbackMonoidal

attribute [-instance]
  isIso_δ_gS

end PresheafOfModules.PullbackMonoidal

namespace PresheafOfModules

attribute [-instance]
  pullback_oplaxMonoidal

end PresheafOfModules

namespace PresheafOfModules.PullbackMonoidal

attribute [-instance]
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb

end PresheafOfModules.PullbackMonoidal

namespace PresheafOfModules

attribute [-instance]
  pullback_monoidal'

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

attribute [-instance]
  preservesBinaryProducts_opensMap
  pullback_monoidal
  sheafify_isLocalization'
  preservesTerminal_opensMap
  pullback₀_monoidal
  preservesFiniteProducts_opensMap
  sheafifyPullback_lifting

end AlgebraicGeometry.Scheme.Modules

attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app
