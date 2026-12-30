/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeParameterLiftAtOriginalPlace
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionComplement
public import Nyll.SchemeTheory.Morphisms.SectionComplementIso

/-! # Compact residue lifts from the one-point parameter model -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- Restoring the two missing sections in a lift of the punctured isomorphism
recovers the given compact isomorphism on the residue fibre. -/
theorem MarkedResidueOpenIsomorphismsLift.exists_compact_iso
    {A C D X Y : Scheme} [IsReduced A] [IsIntegral C] [IsLocallyNoetherian C] [IsNormalIntegral C]
    [IsIntegral D] [IsLocallyNoetherian D] [IsNormalIntegral D]
    {k : Type} [Field k] {s : Spec (.of k) ⟶ A} {c : C ⟶ A} {d : D ⟶ A}
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c]
    [IsIntegral (pullback s c : Scheme)]
    {i : X ⟶ C} {j : Y ⟶ D} [IsOpenImmersion i] [IsOpenImmersion j]
    [QuasiCompact i] [QuasiCompact j] (hlift : MarkedResidueOpenIsomorphismsLift s c d i j)
    (m : A ⟶ C) (n : A ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hx : (Set.range i)ᶜ = Set.range m) (hy : (Set.range j)ᶜ = Set.range n)
    (W : pullback s c ≅ pullback s d) (hW : W.hom ≫ pullback.fst s d = pullback.fst s c)
    (hmark : chosenPlaceResidueSection s c m hm ≫ W.hom = chosenPlaceResidueSection s d n hn) :
    ∃ (F : C ≅ D) (_hF : F.hom ≫ d = c),
      m ≫ F.hom = n ∧ W.hom ≫ pullback.snd s d = pullback.snd s c ≫ F.hom := by
  obtain ⟨H, hOpen⟩ := exists_iso_of_matched_residue_sections s c d i j m n hm hn hx hy W hmark
  obtain ⟨f, hf, hred⟩ := hlift W H hOpen hW
  have hne := residueSection_complement_nonempty s c i m hm hx
  have : Nonempty X := Nonempty.map (pullback.snd s (i ≫ c)) hne
  obtain ⟨F, hF, hbase⟩ := exists_iso_of_section_complements c d i j m n hm hn hx.le hy.le f hf
  have : IsOpenImmersion (coefficientModelMap s c i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback s c i).flip inferInstance
  have : IsIntegral (pullback s (i ≫ c) : Scheme) :=
    isIntegral_of_isOpenImmersion (coefficientModelMap s c i)
  have : IsDominant (coefficientModelMap s c i) :=
    (coefficientModelMap s c i).isDominant_of_isOpenImmersion
  have hmn := section_comp_eq_of_map_complements c d i j m n hm hn hx hy f F hbase hF
  refine ⟨F, hbase, hmn, ext_of_isDominant_of_isSeparated d ?_ (coefficientModelMap s c i) ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hW,
      Category.assoc, hbase, pullback.condition]
  · rw [← Category.assoc, hOpen, Category.assoc, (coefficientBaseChange_isPullback s d j).w,
      ← Category.assoc, hred, Category.assoc, ← hF, ← Category.assoc,
      ← (coefficientBaseChange_isPullback s c i).w, Category.assoc]

end AnabelianGeometry.WeightFiltration
