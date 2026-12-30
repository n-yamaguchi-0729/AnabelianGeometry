/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ProjectiveLine.ProjectiveRigidity
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.RationalConfigurationMatchIso

/-! # Normalize three labelled cusps on an actual split open curve

Changing coordinates to send the three named cusps to 0, infinity and 1
also carries the actual open scheme and retains every other affine label.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The literal finite set of normalized labels defines an isomorphic split
curve, with the same ordering of the three anchors and the same cross ratios. -/
theorem rationalConfiguration_normalize_coordinates
    (k : Type) [Field k] [Infinite k] (s : Finset (Projectivization k (k × k)))
    (a b c : s) (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) :
    let e := normalizeTriple a.val b.val c.val
      (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hcb)
      (Subtype.val_injective.ne hca)
    let t := s.map e.toEmbedding
    let τ := Finset.equivMap e.toEmbedding s
    (τ a).val = affinePoint 0 ∧ (τ b).val = infinityPoint ∧ (τ c).val = affinePoint 1 ∧
      (∀ d : s, d ≠ b → (τ d).val = affinePoint (crossRatio a.val b.val c.val d.val)) ∧
      ∃ F : (k × k) ≃ₗ[k] (k × k),
        (∀ d : s, projectiveLinearEquiv F d.val = (τ d).val) ∧
        ∃ I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
          I.hom ≫ (rationalConfigurationOpen t).ι =
            (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso F).hom ∧
          I.hom ≫ ((rationalConfigurationOpen t).ι ≫ π k 1) =
            (rationalConfigurationOpen s).ι ≫ π k 1 := by
  intro e t τ
  refine ⟨normalizeTriple_first _ _ _ _ _ _, normalizeTriple_second _ _ _ _ _ _,
    normalizeTriple_third _ _ _ _ _ _, ?_, ?_⟩
  · intro d hdb
    exact normalizeTriple_apply _ _ _ _ _ _ _ (Subtype.val_injective.ne hdb)
  · have hratio (d : s) : crossRatio a.val b.val c.val d.val =
        crossRatio (τ a).val (τ b).val (τ c).val (τ d).val :=
      (crossRatio_normalizeTriple _ _ _ _ _ _ _ _ _ _).symm
    have hmatch (d : s) :=
      matchTriples_configuration (fun x : s => x.val) (fun x : s => (τ x).val)
        Subtype.val_injective (Subtype.val_injective.comp τ.injective)
        a b c hab hcb hca hratio d
    have hIso := rationalConfiguration_schemeIso_of_matchTriples k s t τ a b c hab hca hcb hmatch
    exact ⟨_, hIso⟩

end AnabelianGeometry.WeightFiltration
