/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.FiniteEtale.GaloisCategory

/-! # Stabilizers under a change of base point -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Transporting the original marked fibre point gives exactly the
preimage of its stabilizer under the change of base point. -/
theorem stabilizer_basepoint_inverse
    {Y : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]
    {x : Spec (.of Ω) ⟶ Y} {y : Spec (.of Λ) ⟶ Y}
    (t : fiber x ≅ fiber y) (V : FiniteEtale Y) (w : (fiber y).obj V) :
    MulAction.stabilizer π₁ᵉᵗ(x) (t.inv.app V w) =
      (MulAction.stabilizer π₁ᵉᵗ(y) w).comap
        (continuousConjAut t).toMulEquiv.toMonoidHom := by
  let e := FintypeCat.equivEquivIso.symm (t.app V)
  have hw : t.hom.app V (t.inv.app V w) = w := e.apply_symm_apply w
  ext g
  change g.asIso.hom.app V (t.inv.app V w) = t.inv.app V w ↔
    t.hom.app V (g.asIso.hom.app V (t.inv.app V w)) = w
  exact ⟨fun hg => (congrArg (t.hom.app V) hg).trans hw,
    fun hg => e.injective (hg.trans hw.symm)⟩

end AlgebraicGeometry.FiniteEtale
