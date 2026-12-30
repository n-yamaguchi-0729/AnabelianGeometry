/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import StacksFrontier.AlgebraicGeometry.RestrictIso

/-! # Isomorphism locus of a projective Chow modification -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.ChowDatumProj

universe u

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {πZ : Z ⟶ Spec (.of R)}
  (D : ChowDatumProj πZ)

/-- The specified pullback isomorphism restricts to every open in the dense locus. -/
theorem isIso_restrict {W : Z.Opens} (h : W ≤ D.U) : IsIso (D.p ∣_ W) := by
  apply Stacks.RestrictIso.isIso_morphismRestrict_of_le D.p h
  rw [← (isPullback_morphismRestrict D.p D.U).flip.isoPullback_hom_snd]
  infer_instance

end AlgebraicGeometry.ChowDatumProj
