/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Sets.Opens
import StacksFrontier.AlgebraicGeometry.Descent.OpenSubsetFpqc

/-!
# Descent of open subsets under an fpqc morphism

An open subset whose two inverse images in the scheme fibre product agree
descends to a unique open subset of the base by Stacks Tag 03N0 applied to
the fpqc covering consisting of the original morphism.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/-- An open subset invariant under the two projections of an fpqc relation
descends to a unique open subset of its base. -/
theorem existsUnique_open_preimage_of_flat_surjective
    {X Y : Scheme.{u}} (q : Y ⟶ X) [Flat q] [QuasiCompact q] [Surjective q]
    (W : Y.Opens)
    (hW : (pullback.fst q q) ⁻¹ᵁ W = (pullback.snd q q) ⁻¹ᵁ W) :
    ∃! V : X.Opens, q ⁻¹ᵁ V = W := by
  obtain ⟨V, hV, huniq⟩ := AlgebraicGeometry.existsUnique_isOpen_preimage_eq_of_mem_fpqcPrecoverage
    (fun _ : Unit => Y) (fun _ => q) (AlgebraicGeometry.ofArrows_unit_mem_fpqcPrecoverage q)
    (fun _ => W) (fun _ _ => hW)
  exact ⟨V, hV (), fun V' hV' => huniq V' fun _ => hV'⟩

end AlgebraicGeometry.Scheme
