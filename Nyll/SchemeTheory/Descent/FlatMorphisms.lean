/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.Noetherian.Basic
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.StandardFpqcRefinement
import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent

/-!
# Local flatness and faithfully flat descent

Flatness and surjectivity can be verified on open neighborhoods where a morphism
is isomorphic to the pullback of a flat surjection.

A finite affine fpqc refinement over each affine open gives a faithfully flat map
from its section ring to a finite product of Noetherian section rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism locally isomorphic to the pullback of a flat surjection is flat and
surjective. -/
theorem flat_and_surjective_of_forall_exists_iso_morphismRestrict_eq_pullback_fst
    {S D B G : Scheme.{u}} (g : G ⟶ S) [Flat g] [Surjective g] (b : B ⟶ S) (π : D ⟶ B)
    (hloc : ∀ p : B, ∃ U : B.Opens, p ∈ U ∧
      ∃ e : (π ⁻¹ᵁ U : Scheme.{u}) ≅ pullback (U.ι ≫ b) g,
        e.hom ≫ pullback.fst (U.ι ≫ b) g = π ∣_ U) :
    Flat π ∧ Surjective π := by
  have : IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat (Q := RingHom.Flat)
  have localTest (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
      [P.IsStableUnderBaseChange] (hg : P g) : P π := by
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := P) fun p => ?_
    obtain ⟨U, hpU, e, he⟩ := hloc p
    refine ⟨U, hpU, ?_⟩
    rw [← he, P.cancel_left_of_respectsIso]
    exact P.pullback_fst _ _ hg
  exact ⟨localTest @Flat inferInstance, localTest @Surjective inferInstance⟩

/-- The target of an fpqc morphism from a locally Noetherian scheme is locally Noetherian. -/
theorem isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f]
    [IsLocallyNoetherian X] : IsLocallyNoetherian Y := by
  let U : PreZeroHypercover.{u} Y := .singleton f
  have hU : U.presieve₀ ∈ Scheme.fpqcPrecoverage Y := by
    rw [show U.presieve₀ = Presieve.singleton f from PreZeroHypercover.presieve₀_singleton f]
    exact f.singleton_mem_fpqcPrecoverage
  refine ⟨fun V => ?_⟩
  obtain ⟨n, A, _, _, t, -, -, ht, -, hff⟩ :=
    exists_standardFpqcCovering_over_affineOpen U hU V
  have (i : Fin n) : IsNoetherianRing Γ(Spec (A i), ⊤) := by
    let j : Spec (A i) ⟶ X := t i
    have : IsOpenImmersion j := ht i
    have : IsLocallyNoetherian (Spec (A i)) := isLocallyNoetherian_of_isOpenImmersion j
    exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (Spec (A i))⟩
  have : IsNoetherianRing Γ(V.val.toScheme, ⊤) := descent_noetherian _ hff inferInstance
  have hSections := isNoetherianRing_of_ringEquiv _
    (IsOpenImmersion.ΓIsoTop V.val.ι).commRingCatIsoToRingEquiv
  rwa [Scheme.Opens.opensRange_ι] at hSections

end AlgebraicGeometry
