/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionNeighborhoods
public import Nyll.AnabelianGeometry.FiniteField.RationalPointTower
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationDiagram

/-!
# The actual compactification tower of an arithmetic section

The stage over a section neighborhood is the normalization of the original
proper curve in the function field of its actual pointed finite étale cover.
The resulting finite-field rational-point tower is built from the original
scheme morphisms. Stagewise rational points yield a compatible family without
an extra lifting or transition-surjectivity hypothesis.

This is the compactness part of the geometric-section criterion. Identifying
the family with a point whose decomposition subgroup contains the section is
a further assertion, not built into the definition of this tower.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory NeronModelInfra

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v w

variable {k : Type uGeom} [Field k]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (CommRingCat.of k)) [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  {Ω : Type uGeom} [Field Ω] [IsSepClosed Ω] (xi : Spec (CommRingCat.of Ω) ⟶ U)
  {P : Type v} {Γ : Type w} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(xi) →ₜ* P)

/-- Actual compactified covering neighborhoods, with their original maps to `Spec k`. -/
def compactificationDiagram : s.Neighborhood ⥤ Over (Spec (CommRingCat.of k)) :=
  connectedCoverCompactificationDiagram j (s.coverDiagram (fiber xi) ρ) ⋙ Over.map c

/-- Properness of each stage is derived from the finite normalization of the
given proper curve, rather than assumed for an abstract tower. -/
instance compactificationDiagram_isProper (H : s.Neighborhood) :
    IsProper ((s.compactificationDiagram c j xi ρ).obj H).hom :=
  connectedCoverCompactification_isProper j ((s.coverDiagram (fiber xi) ρ).obj H) c

variable [Finite k]

/-- The actual section-neighborhood tower has a compatible rational point
exactly when every compactified covering neighborhood has a rational point. -/
theorem nonempty_compactificationPointTower_iff :
    Nonempty (rationalPointSystem k (s.compactificationDiagram c j xi ρ)).inverseLimit ↔
      ∀ H : s.Neighborhood,
        Nonempty (SchemeHomOver (𝟙 (Spec (CommRingCat.of k)))
          ((s.compactificationDiagram c j xi ρ).obj H).hom) :=
  nonempty_rationalPointTower_iff k (s.compactificationDiagram c j xi ρ)
    s.neighborhoods_directed

end AnabelianGeometry.FiniteField.ArithmeticSection
