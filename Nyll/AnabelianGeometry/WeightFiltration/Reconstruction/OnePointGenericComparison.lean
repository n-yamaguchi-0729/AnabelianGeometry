/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedIsomorphismAtSections
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionDVRLift

/-! # Comparing a marked special fibre to a specified generic point -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- Any geometric fibre inherits a marked isomorphism once it has been lifted
to the models with their two specified sections. -/
theorem OnePointResidueIsomorphismsLift.at_point
    {A S C D G : Scheme} {s : S ⟶ A} {c : C ⟶ A} {d : D ⟶ A}
    {m : A ⟶ C} {n : A ⟶ D} {hm : m ≫ c = 𝟙 _} {hn : n ≫ d = 𝟙 _}
    (h : OnePointResidueIsomorphismsLift s c d m n hm hn)
    (hW : MarkedIsomorphismAt c d s (s ≫ m) (s ≫ n)) (g : G ⟶ A) :
    MarkedIsomorphismAt c d g (g ≫ m) (g ≫ n) := by
  obtain ⟨W, hbase, hpoint⟩ := (markedIsomorphismAt_sections_iff c d m n hm hn s).mp hW
  obtain ⟨F, hF, hmn, _⟩ := h W hbase hpoint
  exact MarkedIsomorphismAt.of_iso F hF
    (by rw [Category.assoc, hm, Category.comp_id]) (by rw [Category.assoc, hmn])

/-- The coefficient maps may pass through an enlargement of the residue
field and through an arbitrary intermediate model. -/
theorem markedIsomorphismAt_of_residueLift
    {B A C D S T G : Scheme} (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (n : B ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (r : A ⟶ B) (q : T ⟶ A) (s : S ⟶ B) (g : G ⟶ B)
    (t : T ⟶ S) (u : G ⟶ A) (hqr : q ≫ r = t ≫ s) (hur : u ≫ r = g)
    (hlift : OnePointResidueIsomorphismsLift q (pullback.snd c r) (pullback.snd d r)
      (baseChangeBoundarySection c r m hm) (baseChangeBoundarySection d r n hn)
      (baseChangeBoundarySection_snd c r m hm) (baseChangeBoundarySection_snd d r n hn))
    (hW : MarkedIsomorphismAt c d s (s ≫ m) (s ≫ n)) :
    MarkedIsomorphismAt c d g (g ≫ m) (g ≫ n) := by
  have hspecial := (markedIsomorphismAt_baseChange_iff c d m n hm hn r q).mpr (by
    rw [hqr, Category.assoc, Category.assoc]
    exact hW.comp t)
  have hgeneric := (markedIsomorphismAt_baseChange_iff c d m n hm hn r u).mp
    (hlift.at_point hspecial u)
  rwa [hur] at hgeneric

end AnabelianGeometry.WeightFiltration
