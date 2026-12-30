/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.OpenImmersionUnit
public import Nyll.SchemeTheory.Modules.Frames.PullbackFrame
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition

import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Nonvanishing
public import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize

/-! # Descent of the frame locus

Use the open of nonvanishing of the original section as the witness.
This makes the descended neighbourhood independent of the choice upstairs.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

theorem nonvanishing_of_frame {X : Scheme.{u}} {M : X.Modules}
    {m : Γ(M, ⊤)} {U : X.Opens} (h : IsFrameOn m U) {x : X} (hx : x ∈ U) :
    x ∈ Stacks.Ample.nonvanishingLocus M m := by
  let t := h.toTrivialization (W := U) le_top le_rfl
  apply (Stacks.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit t m hx).mpr
  have value : Stacks.NonvanishingOpen.trivTop t m = 1 := by
    let e := h.parametrization (W := U) le_top le_rfl
    change e.symm (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op m) = 1
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (one_smul Γ(X, U) _).symm
  rw [value, map_one]
  exact isUnit_one

/-- A single frame open downstairs contains the images of all frame
neighbourhoods of the pulled-back section, without surjectivity. -/
theorem IsInvertible.exists_frame_open_pullback {X X' : Scheme.{u}}
    (p : X' ⟶ X) {M : X.Modules} (h : IsInvertible M) (m : Γ(M, ⊤)) :
    ∃ U : X.Opens, IsFrameOn m U ∧ ∀ V : X'.Opens,
      IsFrameOn (M := (Scheme.Modules.pullback p).obj M) (U := ⊤)
        (((pullbackPushforwardAdjunction p).unit.app M).app ⊤ m) V → V ≤ p ⁻¹ᵁ U := by
  have : Stacks.Ample.IsInvertibleModule X M := h.stacksLine
  refine ⟨Stacks.NonvanishingOpen.nonvanishingOpen X M m,
    fun _ _ j => Stacks.NonvanishingSpelling.bijective_smul X M m j, ?_⟩
  intro V hv x hx
  exact (Stacks.NonvanishingOpen.mem_nonvanishingOpen X M m (p x)).mpr
    ((Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff p M m x).mp
      (nonvanishing_of_frame hv hx))

theorem exists_frame_of_frame_pullback
    {X X' : Scheme.{u}} (p : X' ⟶ X) (M : X.Modules) (hM : Scheme.Modules.IsInvertible M)
    (m : Γ(M, ⊤)) (z : X')
    (h : ∃ U' : X'.Opens, z ∈ U' ∧ ∀ V' : X'.Opens, V' ≤ U' →
      Function.Bijective fun g : Γ(X', V') =>
        g • (((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤) m) :
            Γ((Scheme.Modules.pullback p).obj M, V'))) :
    ∃ U : X.Opens, p z ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective fun g : Γ(X, V) =>
        g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(M, V)) := by
  obtain ⟨U', hz, hs⟩ := h
  obtain ⟨U, hm, lift⟩ := hM.exists_frame_open_pullback p m
  exact ⟨U, lift U' (fun W _ i => hs W i) hz, fun _ i => hm le_top i⟩

end AlgebraicGeometry.Scheme.Modules
