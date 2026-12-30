/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.SectionComplementExtension
public import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift

/-! # Restoring the missing section of a proper normal model -/

public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

private theorem chart_range_after_iso {U V Y : Scheme.{u}} (f : U ≅ V) (j : V ⟶ Y) :
    Set.range (f.hom ≫ j) = Set.range j := by
  change Set.range (j ∘ f.hom) = Set.range j
  have h : Function.Surjective f.hom := f.hom.homeomorph.surjective
  rw [Set.range_comp, Set.range_eq_univ.mpr h, Set.image_univ]

/-- An isomorphism outside one section on each side uniquely determines the
compact isomorphism. The compatibility on the given charts is literal. -/
theorem exists_iso_of_section_complements
    {S X Y U V : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalIntegral X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormalIntegral Y] [Nonempty U]
    (c : X ⟶ S) (d : Y ⟶ S) [IsProper c] [IsProper d]
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    [QuasiCompact i] [QuasiCompact j]
    (m : S ⟶ X) (n : S ⟶ Y) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hX : (Set.range i)ᶜ ⊆ Set.range m) (hY : (Set.range j)ᶜ ⊆ Set.range n)
    (f : U ≅ V) (hf : f.hom ≫ j ≫ d = i ≫ c) :
    ∃ F : X ≅ Y, i ≫ F.hom = f.hom ≫ j ∧ F.hom ≫ d = c := by
  have : Nonempty V := Nonempty.map f.hom inferInstance
  have : IsIntegral U := isIntegral_of_isOpenImmersion i
  have : IsIntegral V := isIntegral_of_isOpenImmersion j
  have : IsDominant i := i.isDominant_of_isOpenImmersion
  have : IsDominant j := j.isDominant_of_isOpenImmersion
  obtain ⟨g, hg, hgc⟩ := exists_extension_of_section_complement c d i (f.hom ≫ j)
    (by rw [Category.assoc, hf]) n hn (by rw [chart_range_after_iso]; exact hY)
  obtain ⟨k, hk, hkd⟩ := exists_extension_of_section_complement d c j (f.symm.hom ≫ i)
    (by rw [Category.assoc, ← hf, Iso.symm_hom, Iso.inv_hom_id_assoc]) m hm
    (by rw [chart_range_after_iso]; exact hX)
  have hgk : g ≫ k = 𝟙 X := by
    refine ext_of_isDominant_of_isSeparated c ?_ i ?_
    · rw [Category.assoc, hkd, hgc, Category.id_comp]
    · rw [← Category.assoc, hg, Category.assoc, hk, Iso.symm_hom, Iso.hom_inv_id_assoc,
        Category.comp_id]
  have hkg : k ≫ g = 𝟙 Y := by
    refine ext_of_isDominant_of_isSeparated d ?_ j ?_
    · rw [Category.assoc, hgc, hkd, Category.id_comp]
    · rw [← Category.assoc, hk, Category.assoc, hg, Iso.symm_hom, Iso.inv_hom_id_assoc,
        Category.comp_id]
  exact ⟨⟨g, k, hgk, hkg⟩, hg, hgc⟩

/-- The compact isomorphism takes the missing section to its counterpart
over a reduced base. -/
theorem section_comp_eq_of_map_complements
    {S X Y U V : Scheme.{u}} [IsReduced S]
    (c : X ⟶ S) (d : Y ⟶ S) [IsSeparated d] (i : U ⟶ X) (j : V ⟶ Y)
    (m : S ⟶ X) (n : S ⟶ Y) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hx : (Set.range i)ᶜ = Set.range m) (hy : (Set.range j)ᶜ = Set.range n)
    (f : U ≅ V) (F : X ≅ Y) (hF : F.hom ≫ d = c) (h : i ≫ F.hom = f.hom ≫ j) :
    m ≫ F.hom = n := by
  have : IsClosedImmersion (n ≫ d) := by rw [hn]; infer_instance
  have : IsClosedImmersion n := IsClosedImmersion.of_comp n d
  have hsub : Set.range (m ≫ F.hom) ⊆ Set.range n := by
    rintro _ ⟨a, rfl⟩
    rw [← hy]
    intro hz
    rw [← chart_range_after_iso f j, ← h] at hz
    obtain ⟨u, hu⟩ := hz
    have hmiss : m a ∉ Set.range i := by
      change m a ∈ (Set.range i)ᶜ
      rw [hx]
      exact Set.mem_range_self _
    exact hmiss ⟨u, F.hom.homeomorph.injective hu⟩
  obtain ⟨g, hg⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset n (m ≫ F.hom) hsub
  have hgid : g = 𝟙 S := by
    calc
      g = g ≫ n ≫ d := by rw [hn, Category.comp_id]
      _ = 𝟙 S := by rw [← Category.assoc, hg, Category.assoc, hF, hm]
  rw [← hg, hgid, Category.id_comp]

end AlgebraicGeometry
