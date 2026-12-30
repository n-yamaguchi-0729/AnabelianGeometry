/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Closure

import StacksFrontier.Topology.Sheaves.Functors.Pushforward.ProperPushforward

/-!
# Local frames on a common basic open subset
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

/-- If the given sections supply local frames along a fibre, they also supply local frames
over some basic open neighbourhood of the base point. -/
theorem exists_basicOpen_forall_exists_frame
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [UniversallyClosed f]
    (M : X.Modules) {ι : Type*} [Finite ι] (m : ι → Γ(M, ⊤)) (𝔭 : PrimeSpectrum R)
    (hgen : ∀ x : X, f x = 𝔭 → ∃ (i : ι) (U : X.Opens), x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective fun g : Γ(X, V) =>
        g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (m i) : Γ(M, V))) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧ ∀ x : X, f x ∈ PrimeSpectrum.basicOpen g →
      ∃ (i : ι) (U : X.Opens), x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
        Function.Bijective fun g : Γ(X, V) =>
          g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (m i) : Γ(M, V)) := by
  let Generates (i : ι) (U : X.Opens) : Prop := ∀ V : X.Opens, V ≤ U →
    Function.Bijective fun g : Γ(X, V) =>
      g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (m i) : Γ(M, V))
  let W : X.Opens := ⨆ (i : ι) (U : {U : X.Opens // Generates i U}), U.val
  have hfibre (x : X) (hx : f x = 𝔭) : x ∈ W := by
    obtain ⟨i, U, hxU, hU⟩ := hgen x hx
    simp only [W, Opens.mem_iSup]
    exact ⟨i, ⟨U, hU⟩, hxU⟩
  obtain ⟨B, hB, h𝔭B, hBW⟩ := Stacks.Topology.exists_isOpen_preimage_subset_of_isClosedMap
    f.isClosedMap W.isOpen hfibre
  obtain ⟨_, ⟨g, rfl⟩, h𝔭g, hgB⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h𝔭B hB
  refine ⟨g, h𝔭g, fun x hx => ?_⟩
  have hxW : x ∈ W := hBW (hgB hx)
  simp only [W, Opens.mem_iSup] at hxW
  obtain ⟨i, U, hxU⟩ := hxW
  exact ⟨i, U.val, hxU, U.property⟩

end AlgebraicGeometry.Scheme.Modules
