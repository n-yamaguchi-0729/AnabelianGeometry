/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Tensor.TensorWithFrame

/-! # Tensor products of frames -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L M : X.Modules} {U V : X.Opens} {s : Γ(L, U)} {t : Γ(M, U)}

/-- First parametrize the sections of L by the frame s, then tensor with t. -/
theorem IsFrameOn.tensorSections (hs : IsFrameOn s V) (ht : IsFrameOn t V) :
    IsFrameOn (Modules.tensorSections s t) V := by
  intro W i j
  let f := hs.parametrization i j
  let g := fun m : Γ(L, W) => Modules.tensorSections m (M.presheaf.map (homOfLE i).op t)
  have eq : (fun a : Γ(X, W) =>
      a • (L ⊗ M).presheaf.map (homOfLE i).op (Modules.tensorSections s t)) = g ∘ f := by
    funext a
    rw [map_homOfLE_tensorSections]
    exact (tensorSections_smul_left a (L.presheaf.map (homOfLE i).op s)
      (M.presheaf.map (homOfLE i).op t)).symm
  rw [eq]
  exact (ht.bijective_tensorSections L i j).comp f.bijective

/-- The section powers follow the Stacks tensor-power recursion. -/
theorem IsFrameOn.tensorPowSection (hs : IsFrameOn s V) (n : ℕ) :
    IsFrameOn (Modules.tensorPowSection s n) V :=
  Nat.rec (motive := fun d => IsFrameOn (Modules.tensorPowSection s d) V)
    (isFrameOn_unitSection (X := X) (U := U) V) (fun _ h => h.tensorSections hs) n

end AlgebraicGeometry.Scheme.Modules
