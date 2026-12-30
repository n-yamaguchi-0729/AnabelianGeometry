/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.ArbitraryModule.LocalSurjectivity
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.LocalGeneration

/-! # Local generation by the pullback unit on a prescribed neighbourhood

Start on the inverse image of the prescribed target neighbourhood.
Shrinking the target of the Stacks generating sections then only enlarges
their span on the chosen source open.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem pullback_locally_mem_span_unit
    {X Y : Scheme.{u}} (ψ : X ⟶ Y) (E : Y.Modules) {W : X.Opens}
    (y : Γ((pullback ψ).obj E, W)) {x : X} (hx : x ∈ W)
    {U₀ : Y.Opens} (hU₀ : ψ.base x ∈ U₀) :
    ∃ (U : Y.Opens) (W' : X.Opens) (i : W' ≤ W) (j : W' ≤ ψ ⁻¹ᵁ U), U ≤ U₀ ∧ x ∈ W' ∧
      ((pullback ψ).obj E).presheaf.map (homOfLE i).op y ∈
        Submodule.span Γ(X, W') (Set.range fun e : Γ(E, U) =>
          ((pullback ψ).obj E).presheaf.map (homOfLE j).op
            ((((pullbackPushforwardAdjunction ψ).unit.app E).app U e :
              Γ((pullback ψ).obj E, ψ ⁻¹ᵁ U)))) := by
  let F := (pullback ψ).obj E
  let V := W ⊓ ψ ⁻¹ᵁ U₀
  let i : V ≤ W := inf_le_left
  obtain ⟨A, a, U, b, ha, sections⟩ := exists_span_pullbackSection ψ E V
    (F.presheaf.map (homOfLE i).op y) x ⟨hx, hU₀⟩
  have j : A ≤ ψ ⁻¹ᵁ (U ⊓ U₀) := fun _ hp => ⟨b hp, (a hp).2⟩
  refine ⟨U ⊓ U₀, A, a.trans i, j, inf_le_right, ha, ?_⟩
  have generators := span_pullbackSection_mono ψ E U (U ⊓ U₀) inf_le_left A j b sections
  have res : F.presheaf.map (homOfLE a).op (F.presheaf.map (homOfLE i).op y) =
      F.presheaf.map (homOfLE (a.trans i)).op y :=
    (PresheafOfModules.map_comp_apply F.val (homOfLE i).op (homOfLE a).op y).symm
  rw [← res]
  exact generators

end AlgebraicGeometry.Scheme.Modules
