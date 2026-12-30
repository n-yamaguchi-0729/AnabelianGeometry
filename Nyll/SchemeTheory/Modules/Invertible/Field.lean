/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Corner

/-! # Invertible modules on the spectrum of the original field

The open trivializing neighborhood of the unique point is the whole spectrum.
Pullback along its inclusion is an equivalence of module categories.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

/-- An invertible module on the spectrum of a field is isomorphic to the unit module. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field
    (k : Type u) [Field k] (L : (Spec (CommRingCat.of k)).Modules) (hL :
        Scheme.Modules.IsInvertible L) :
    Nonempty (L ≅ 𝟙_ (Spec (CommRingCat.of k)).Modules) := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := hL.exists_trivialization (IsLocalRing.closedPoint k)
  have surj : Surjective U.ι := by
    constructor
    intro y
    change y ∈ Set.range U.ι.base
    rw [Scheme.Opens.range_ι, show y = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
    exact hxU
  let _ : IsIso U.ι := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, surj⟩
  let _ : (Scheme.Modules.pullback U.ι).IsEquivalence :=
    Stacks.AlgebraicGeometry.AffineBaseChangeIso.isEquivalence_pullback U.ι
  exact ⟨(Scheme.Modules.pullback U.ι).preimageIso
    (e ≪≫ (Scheme.Modules.pullbackUnitIso U.ι).symm)⟩
