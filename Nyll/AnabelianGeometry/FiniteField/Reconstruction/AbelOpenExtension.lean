/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Set

/-! # Extending a bijection across boundaries of the same cardinality -/

public section

namespace AlgebraicCurve.CurveModel

/-- With no restriction on the boundary correspondence, equality of
the two finite cardinalities gives an extension to the compact sets. -/
theorem exists_extension_of_open_injections {X Y U V : Type*}
    (x : X → U) (y : Y → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (f : X ≃ Y) {S : Finset U} {T : Finset V} (hs : (Set.range x)ᶜ = (↑S : Set U))
    (ht : (Set.range y)ᶜ = (↑T : Set V)) (hc : S.card = T.card) :
    ∃ e : U ≃ V, ∀ i, e (x i) = y (f i) := by
  classical
  let g := ((Equiv.ofInjective x hx).symm.trans f).trans (Equiv.ofInjective y hy)
  let a : S ≃ T := S.equivFin.trans (Finset.equivFinOfCardEq hc.symm).symm
  let b := ((Set.equivOfEq hs).trans a).trans (Set.equivOfEq ht).symm
  let E := (Equiv.Set.compl g).symm b
  refine ⟨E.val, fun i => (E.property (Equiv.ofInjective x hx i)).trans ?_⟩
  unfold g
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

end AlgebraicCurve.CurveModel
