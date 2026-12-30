/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.FundamentalGroup.FiniteEtaleTransfer
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.FundamentalGroup.GaloisCovers
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-!
# Topological finite generation from an open subscheme

The étale fundamental group of a normal locally Noetherian integral
scheme is a quotient of that of every nonempty open subscheme. Thus
one can bound the deck groups on a simpler base to which an open of
the given scheme admits a finite étale morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.FiniteGeneration

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

universe u

variable {U V X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  [IsNormalIntegral X] [IsLocallyNoetherian X]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']

/-- A generator bound descends from a nonempty open to the whole normal
locally Noetherian integral scheme, at an arbitrary geometric point. -/
theorem topologicallyGeneratedByAtMost_fundamentalGroup_of_openImmersion
    (j : U ⟶ X) [IsOpenImmersion j] (u : Spec (.of Ω) ⟶ U) (x : Spec (.of Ω') ⟶ X)
    {d : ℕ} (h : TopologicallyGeneratedByAtMost d π₁ᵉᵗ(u)) :
    TopologicallyGeneratedByAtMost d π₁ᵉᵗ(x) := by
  have : Nonempty U := ⟨u (Classical.arbitrary _)⟩
  have hg := TopologicallyGeneratedByAtMost.of_surjective (fundamentalGroupHom j u)
    (fundamentalGroupHom_surjective_of_isOpenImmersion j u) h
  obtain ⟨t⟩ := nonempty_fiber_iso (u ≫ j) x
  let e := fundamentalGroupIsoOfFiberIso (u ≫ j) x t
  exact TopologicallyGeneratedByAtMost.of_surjective e.toContinuousMonoidHom e.surjective hg

/-- Topological finite generation descends from an open subscheme.
The target geometric point may lie outside the open. -/
theorem topologicallyFinitelyGenerated_fundamentalGroup_of_openImmersion
    (j : U ⟶ X) [IsOpenImmersion j] (u : Spec (.of Ω) ⟶ U) (x : Spec (.of Ω') ⟶ X)
    (h : TopologicallyFinitelyGenerated π₁ᵉᵗ(u)) :
    TopologicallyFinitelyGenerated π₁ᵉᵗ(x) := by
  rw [topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost] at h ⊢
  obtain ⟨d, hd⟩ := h
  exact ⟨d, topologicallyGeneratedByAtMost_fundamentalGroup_of_openImmersion j u x hd⟩

/-- A uniform generator bound on the Galois deck groups over `V` suffices
for finite generation on `X` whenever a nonempty open of `X` is finite
étale over `V`. No compatible choice of points is required. -/
theorem topologicallyFinitelyGenerated_fundamentalGroup_of_open_finiteEtale
    [ConnectedSpace V] [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    (f : U ⟶ V) [IsFiniteEtale f] (x : Spec (.of Ω) ⟶ X) {d : ℕ}
    (h : ∀ (Y : FiniteEtale V) [IsGalois Y], ∃ t : Finset (Aut Y), t.card ≤ d ∧
      Subgroup.closure (t : Set (Aut Y)) = ⊤) :
    TopologicallyFinitelyGenerated π₁ᵉᵗ(x) := by
  let u := U.algClosedPointHom (Classical.arbitrary U)
  have hv := topologicallyGeneratedByAtMost_fundamentalGroup_of_galoisCovers (u ≫ f) h
  have hu := topologicallyFinitelyGenerated_fundamentalGroup_of_lift (FiniteEtale.mk f) u
    (topologicallyFinitelyGenerated_iff_exists_topologicallyGeneratedByAtMost.mpr ⟨d, hv⟩)
  exact topologicallyFinitelyGenerated_fundamentalGroup_of_openImmersion j u x hu

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
