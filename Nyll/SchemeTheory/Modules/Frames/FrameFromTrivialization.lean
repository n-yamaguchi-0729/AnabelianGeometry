/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameGeneration
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.Frames.Frames

/-! # Local frames in unit coordinates -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open LocalTrivialization

/-- In unit coordinates scalar multiplication by the chosen frame has inverse
given by the coordinate map, compatibly on every smaller open. -/
theorem LocalTrivialization.isFrameOn_frame {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    IsFrameOn (frame M U e) U := by
  intro W h _
  change Function.Bijective (fun a : Γ(X, W) => a • rM M h (frame M U e))
  refine Function.bijective_iff_has_inverse.mpr ⟨ψ M U e h, ?_, ?_⟩
  · intro a
    rw [ψ_smul, ψ_rM_frame, mul_one]
  · exact fun m => (eq_smul_frame M U e h m).symm

/-- A pullback trivialization on an open subset supplies a frame. -/
theorem exists_isFrameOn_of_pullback_iso_unit {X : Scheme.{u}} {M : X.Modules} (U : X.Opens)
    (eU : (pullback U.ι).obj M ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf) :
    ∃ s : Γ(M, U), IsFrameOn s U := by
  let model := (restrictFunctorIsoPullback U.ι).app M ≪≫ eU
  exact ⟨_, isFrameOn_frame M U model⟩

/-- An invertible module has a frame on a neighborhood of each point. -/
theorem IsInvertible.exists_isFrameOn {X : Scheme.{u}} {M : X.Modules}
    (hM : IsInvertible M) (x : X) :
    ∃ (U : X.Opens) (s : Γ(M, U)), x ∈ U ∧ IsFrameOn s U := by
  refine (hM.exists_trivialization x).imp fun U data => ?_
  obtain ⟨e⟩ := data.2
  exact (exists_isFrameOn_of_pullback_iso_unit U e).imp fun _ hs => ⟨data.1, hs⟩

end AlgebraicGeometry.Scheme.Modules
