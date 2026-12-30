/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationBoundary
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSquareBoundary

/-!
# Nonempty boundary of the original finite-cover compactification

The actual normalization is finite and extends the original surjective
connected finite etale cover. Its original boundary is therefore nonempty
whenever the base open curve has nonempty boundary. No Galois condition,
characteristic restriction, or extension of the coefficient field is used.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

variable {C U : Scheme.{u}}
  [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  (W : FiniteEtale U) [IsConnected W]

/-- The actual normalization compactification maps onto the original ambient
curve because it finitely extends the original surjective cover of its dense
open subscheme. -/
theorem connectedCoverCompactification_surjective :
    Function.Surjective (connectedCoverGenericComposite W ≫ j).fromNormalization := by
  have hIntegral : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsIntegral ((Functor.id Scheme.{u}).obj W.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit U).obj W.right) := inferInstanceAs (IsIntegral U)
  have : IsFiniteEtale W.hom := W.prop
  have : Surjective W.hom := IsFiniteEtale.surjective W.hom
  have : IsFinite (connectedCoverGenericComposite W ≫ j).fromNormalization :=
    connectedCoverCompactification_isFinite j W
  exact surjective_finite_extension_of_open_square j W.hom W.hom.surjective
    (connectedCoverCompactificationInclusion j W)
    (connectedCoverGenericComposite W ≫ j).fromNormalization
    (connectedCoverCompactificationInclusion_comp j W)

/-- Nonempty boundary passes to the same actual normalization containing the
original connected finite etale cover, by lifting an original omitted point. -/
theorem connectedCoverCompactification_boundary_nonempty
    (hboundary : ((Set.range j)ᶜ).Nonempty) :
    ((Set.range (connectedCoverCompactificationInclusion j W))ᶜ).Nonempty := by
  obtain ⟨x, hx⟩ := hboundary
  obtain ⟨y, hy⟩ := connectedCoverCompactification_surjective j W x
  refine ⟨y, ?_⟩
  change y ∉ Set.range (connectedCoverCompactificationInclusion j W)
  rw [not_mem_range_connectedCoverCompactificationInclusion, hy]
  exact hx

end AlgebraicGeometry.FiniteEtale
