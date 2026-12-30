/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionCompactifications
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AbsoluteCompactificationPoint

/-!
# A common actual normalization point for section neighborhoods

Stagewise rational points supply a compatible family by finite-point compactness.
The actual normalization in the geometric generic field then has a single point
over that entire family. All cover base points and their compatibility are
supplied by the original pointed-cover construction.

The rational points are over the displayed field `k`. To apply this to sections
over an open Galois subgroup, first use the actual finite constant-field base
change; replacing `k^G`-rational points by `k`-rational points is not valid.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory NeronModelInfra

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v w

variable {k : Type uGeom} [Field k] [Finite k]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (CommRingCat.of k)) [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  (Ω : Type uGeom) [Field Ω] [IsSepClosed Ω] [Algebra U.functionField Ω]
  {P : Type v} {Γ : Type w} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)

/-- Stagewise rational points give one actual absolute-normalization point whose
image in every section neighborhood is an actual rational point over the same field. -/
theorem exists_absolutePoint_of_neighborhood_rationalPoints
    (h : ∀ H : s.Neighborhood,
      Nonempty (SchemeHomOver (𝟙 (Spec (CommRingCat.of k)))
        ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom)) :
    ∃ z : (U.genericExtensionMorphism Ω ≫ j).normalization, ∀ H : s.Neighborhood,
      ∃ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k)))
          ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom,
        connectedCoverAbsoluteNormalizationMap Ω j
          ((s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H)
          (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H) z =
          y.val (IsLocalRing.closedPoint k) := by
  obtain ⟨a⟩ :=
    (s.nonempty_compactificationPointTower_iff c j (U.genericExtensionMorphism Ω) ρ).mpr h
  let D := s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ
  let C := s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ
  have ha := (rationalPointSystem_compatible_iff k C a.val).mp a.property
  obtain ⟨z, hz⟩ := exists_absoluteNormalizationPoint_of_compatible_rationalPoints
    Ω j k c D (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ)
      (fun H K hHK => s.coverPoint_naturality
        (fiber (U.genericExtensionMorphism Ω)) ρ (homOfLE hHK))
      (fun H => (a.val H).val) (fun H => (a.val H).property)
      ha (fun H K => ⟨s.intersection H K,
        show H.val ⊓ K.val ≤ H.val from inf_le_left,
        show H.val ⊓ K.val ≤ K.val from inf_le_right⟩)
  exact ⟨z, fun H => ⟨a.val H, hz H⟩⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
