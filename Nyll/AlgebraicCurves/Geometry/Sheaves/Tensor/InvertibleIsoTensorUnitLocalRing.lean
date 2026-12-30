/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions

/-! # Triviality at a point whose only neighborhood is the whole scheme -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (nonempty_iso_unit_of_isFrameOn_top)

theorem IsInvertible.trivial_of_only_top {X : Scheme.{u}} {L : X.Modules}
    (h : IsInvertible L) (x : X) (hx : ∀ U : X.Opens, x ∈ U → U = ⊤) :
    Nonempty (L ≅ 𝟙_ X.Modules) := by
  obtain ⟨U, s, mem, basis⟩ := h.exists_isFrameOn x
  obtain rfl := hx U mem
  exact nonempty_iso_unit_of_isFrameOn_top s basis

theorem IsInvertible.nonempty_iso_tensorUnit_of_isLocalRing
    {A : Type u} [CommRing A] [IsLocalRing A] {N : (Spec (CommRingCat.of A)).Modules}
    (hN : IsInvertible N) : Nonempty (N ≅ 𝟙_ (Spec (CommRingCat.of A)).Modules) :=
  hN.trivial_of_only_top (IsLocalRing.closedPoint A) fun U => (IsLocalRing.closedPoint_mem_iff U).mp

end AlgebraicGeometry.Scheme.Modules
