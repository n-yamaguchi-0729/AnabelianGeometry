/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import StacksFrontier.AlgebraicGeometry.SheafDescent.Basic

/-! # The Stacks basis of a local trivialization -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.LocalTrivialization

universe u

variable {X : Scheme.{u}} (M : X.Modules)

section

variable (V : X.Opens) (e : M.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)

/-- Regard the transported section maps as linear coordinates. -/
noncomputable def coordinateEquiv {W : X.Opens} (h : W ≤ V) :
    Γ(M, W) ≃ₗ[Γ(X, W)] Γ(X, W) where
  toFun := ψ M V e h
  invFun := ψinv M V e h
  left_inv := ψinv_ψ M V e h
  right_inv := ψ_ψinv M V e h
  map_add' x y := by
    let f := M.presheaf.map (homOfLE (hat_le V h)).op
    let g := (e.hom.app (V.ι ⁻¹ᵁ W)).hom
    let k := (X.presheaf.map (homOfLE (le_hat V h)).op).hom
    change k (g (f (x + y))) = k (g (f x)) + k (g (f y))
    erw [map_add f.hom, map_add g, map_add k]
  map_smul' a x := ψ_smul M V e h a x

/-- Restriction gives a sectionwise trivialization on the original site. -/
noncomputable def sectionwise :
    Stacks.SheafDescent.Trivialization X.presheaf M.val V where
  θ _ i := coordinateEquiv M V e i.le
  θ_naturality {_ _} i j x := ψ_res M V e i.le j.le x

/-- The Stacks basis itself, viewed as a section on the ambient scheme. -/
noncomputable def frame : Γ(M, V) :=
  (sectionwise M V e).basis

theorem ψ_frame : ψ M V e le_rfl (frame M V e) = 1 :=
  (sectionwise M V e).θ_basis

theorem ψ_rM_frame {W : X.Opens} (hWV : W ≤ V) :
    ψ M V e hWV (rM M hWV (frame M V e)) = 1 :=
  (sectionwise M V e).θ_basisAt (homOfLE hWV)

theorem eq_smul_frame {W : X.Opens} (hWV : W ≤ V) (m : Γ(M, W)) :
    m = ψ M V e hWV m • rM M hWV (frame M V e) :=
  (sectionwise M V e).eq_smul_basisAt (homOfLE hWV) m

end

/-- Generation on all neighbourhoods of a point inside the given open. -/
def IsGeneratorAt (U : X.Opens) (s : Γ(M, U)) (y : X) : Prop :=
  ∀ (W : X.Opens) (h : W ≤ U), y ∈ W → ∀ m : Γ(M, W), ∃ a : Γ(X, W), m = a • rM M h s

theorem isGeneratorAt_frame (V : X.Opens)
    (e : M.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) (y : X) :
    IsGeneratorAt M V (frame M V e) y := by
  intro W i _ x
  exact ⟨coordinateEquiv M V e i x, (sectionwise M V e).eq_smul_basisAt (homOfLE i) x⟩

theorem isGeneratorAt_rM {U W : X.Opens} (h : W ≤ U) (s : Γ(M, U)) (y : X)
    (hs : IsGeneratorAt M U s y) :
    IsGeneratorAt M W (rM M h s) y := by
  intro A i hx x
  rw [rM_rM]
  exact hs A (i.trans h) hx x

end AlgebraicGeometry.Scheme.Modules.LocalTrivialization
