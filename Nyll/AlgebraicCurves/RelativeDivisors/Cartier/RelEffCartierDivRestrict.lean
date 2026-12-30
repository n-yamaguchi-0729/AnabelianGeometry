/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.SupportedInComapEq

/-! # Restriction and extension for simultaneous opens of curve and base -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ) (V : S.Opens) (U : 𝒞.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) {T : Scheme.{u}} (gV : T ⟶ V) (g : T ⟶ S) (hg : gV ≫ V.ι = g)

/-- The comparison preserves the test scheme and includes the restricted curve. -/
noncomputable def resProdMap : pullback (f.resLE V U hUV) gV ⟶ pullback f g :=
  pullback.lift (pullback.fst (f.resLE V U hUV) gV ≫ U.ι)
    (pullback.snd (f.resLE V U hUV) gV ≫ 𝟙 T) (by
    rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f hUV, ← Category.assoc,
      pullback.condition, Category.assoc, hg, Category.assoc, Category.id_comp])

private theorem comparison_eq_map : resProdMap f V U hUV gV g hg =
    pullback.map (f.resLE V U hUV) gV f g U.ι (𝟙 T) V.ι
      (Scheme.Hom.resLE_comp_ι f hUV) (hg.trans (Category.id_comp g).symm) := rfl

instance isOpenImmersion_resProdMap : IsOpenImmersion (resProdMap f V U hUV gV g hg) := by
  rw [comparison_eq_map]
  infer_instance

@[reassoc (attr := simp)]
lemma resProdMap_fst : resProdMap f V U hUV gV g hg ≫ pullback.fst f g = pullback.fst _ _ ≫ U.ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma resProdMap_snd : resProdMap f V U hUV gV g hg ≫ pullback.snd f g = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

lemma isPullback_of_comp_mono {A B W Z : Scheme.{u}} (a : A ⟶ W) (b : B ⟶ W) (i : W ⟶ Z) [Mono i]
    {a' : A ⟶ Z} {b' : B ⟶ Z} (ha : a ≫ i = a') (hb : b ≫ i = b') :
    IsPullback (pullback.fst a b) (pullback.snd a b) a' b' := by
  refine IsPullback.mk' ?_ (fun _ _ _ h k => pullback.hom_ext h k) ?_
  · rw [← ha, ← hb, ← Category.assoc, pullback.condition, Category.assoc]
  · intro X l m h
    have eq : l ≫ a = m ≫ b := by
      apply (cancel_mono i).mp
      rw [Category.assoc, Category.assoc, ha, hb, h]
    exact ⟨pullback.lift l m eq, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

lemma isPullback_resProdMap :
    IsPullback (resProdMap f V U hUV gV g hg) (pullback.fst (f.resLE V U hUV) gV)
      (pullback.fst f g) U.ι :=
  sourceComparison_isPullback U.ι V.ι (Scheme.Hom.resLE_comp_ι f hUV) hg
    (resProdMap f V U hUV gV g hg) (resProdMap_fst f V U hUV gV g hg)
    (resProdMap_snd f V U hUV gV g hg)

lemma range_resProdMap :
    Set.range (resProdMap f V U hUV gV g hg) = (pullback.fst f g) ⁻¹' (U : Set 𝒞) := by
  rw [comparison_eq_map, sourceComparison_range, Scheme.Opens.range_ι]

lemma range_resProdMap' :
    Set.range (resProdMap f V U hUV gV g hg) = ((pullback.fst f g) ⁻¹ᵁ U : (pullback f g).Opens) :=
  range_resProdMap f V U hUV gV g hg

section Restriction

variable (D : RelEffCartierDiv f r g) (hD : D.SupportedIn U)

include hD in
lemma isIso_pullback_snd_resProdMap :
    IsIso (pullback.snd (resProdMap f V U hUV gV g hg) D.I.subschemeι) :=
  isIso_snd_of_support_in_range D.I (resProdMap f V U hUV gV g hg)
    (by rw [range_resProdMap]; exact hD)

/-- Restrict the entire finite family without changing the test scheme. -/
noncomputable def restrictAlong : RelEffCartierDiv (f.resLE V U hUV) r gV :=
  restrictAcross D (f.resLE V U hUV) gV (resProdMap f V U hUV gV g hg)
    (resProdMap_snd f V U hUV gV g hg) (by rw [range_resProdMap]; exact hD)

@[simp] lemma restrictAlong_I :
    (restrictAlong f r V U hUV gV g hg D hD).I = D.I.comap (resProdMap f V U hUV gV g hg) := rfl

end Restriction

section Extension

variable (D' : RelEffCartierDiv (f.resLE V U hUV) r gV)

instance isClosedImmersion_subschemeι_resProdMap [IsSeparated f] :
    IsClosedImmersion (D'.I.subschemeι ≫ resProdMap f V U hUV gV g hg) :=
  closed_image_over_separated D' _ (resProdMap_snd f V U hUV gV g hg)

variable [IsSeparated f]

/-- Extend by taking the closed image inside the product. -/
noncomputable def extendAlong : RelEffCartierDiv f r g :=
  extendAcross D' f g (resProdMap f V U hUV gV g hg) (resProdMap_snd f V U hUV gV g hg)

@[simp] lemma extendAlong_I :
    (extendAlong f r V U hUV gV g hg D').I = (D'.I.subschemeι ≫ resProdMap f V U hUV gV g
      hg).ker := rfl

lemma extendAlong_supportedIn : (extendAlong f r V U hUV gV g hg D').SupportedIn U := by
  have range := support_map_subset_range D'.I (resProdMap f V U hUV gV g hg)
  rw [range_resProdMap] at range
  exact range

@[simp] lemma extendAlong_restrictAlong (D : RelEffCartierDiv f r g) (hD : D.SupportedIn U) :
    extendAlong f r V U hUV gV g hg (restrictAlong f r V U hUV gV g hg D hD) = D :=
  RelEffCartierDiv.ext (map_comap_of_support_in_range D.I (resProdMap f V U hUV gV g hg)
    (by rw [range_resProdMap]; exact hD))

@[simp] lemma restrictAlong_extendAlong (D' : RelEffCartierDiv (f.resLE V U hUV) r gV) :
    restrictAlong f r V U hUV gV g hg (extendAlong f r V U hUV gV g hg D')
      (extendAlong_supportedIn f r V U hUV gV g hg D') = D' :=
  RelEffCartierDiv.ext (comap_map_of_closed_image D'.I (resProdMap f V U hUV gV g hg))

end Extension

lemma isPullback_mapOnProdOver_resProdMap {T₁ T₂ : Scheme.{u}} {gV₁ : T₁ ⟶ V} {gV₂ : T₂ ⟶ V}
    {g₁ : T₁ ⟶ S} {g₂ : T₂ ⟶ S} (hg₁ : gV₁ ≫ V.ι = g₁) (hg₂ : gV₂ ≫ V.ι = g₂)
    (φ : T₁ ⟶ T₂) (hφV : φ ≫ gV₂ = gV₁) (hφ : φ ≫ g₂ = g₁) :
    IsPullback (mapOnProdOver (f.resLE V U hUV) φ hφV) (resProdMap f V U hUV gV₁ g₁ hg₁)
      (resProdMap f V U hUV gV₂ g₂ hg₂) (mapOnProdOver f φ hφ) := by
  have outer := (isPullback_mapOnProdOver (f.resLE V U hUV) φ hφV).flip
  rw [← resProdMap_snd f V U hUV gV₁ g₁ hg₁, ← resProdMap_snd f V U hUV gV₂ g₂ hg₂] at outer
  apply IsPullback.flip
  refine IsPullback.of_right outer ?_ (isPullback_mapOnProdOver f φ hφ).flip
  apply pullback.hom_ext
  · simp only [Category.assoc, mapOnProdOver_fst, resProdMap_fst, mapOnProdOver_fst_assoc]
  · simp only [Category.assoc, mapOnProdOver_snd, resProdMap_snd, resProdMap_snd_assoc]

variable [IsSeparated f] in
lemma extendAlong_pullbackAlong {T₁ T₂ : Scheme.{u}} {gV₁ : T₁ ⟶ V} {gV₂ : T₂ ⟶ V}
    {g₁ : T₁ ⟶ S} {g₂ : T₂ ⟶ S} (hg₁ : gV₁ ≫ V.ι = g₁) (hg₂ : gV₂ ≫ V.ι = g₂)
    (D' : RelEffCartierDiv (f.resLE V U hUV) r gV₂) (φ : T₁ ⟶ T₂) (hφV : φ ≫ gV₂ = gV₁)
    (hφ : φ ≫ g₂ = g₁) :
    extendAlong f r V U hUV gV₁ g₁ hg₁ (D'.pullbackAlong φ hφV) =
      (extendAlong f r V U hUV gV₂ g₂ hg₂ D').pullbackAlong φ hφ := by
  let A := extendAlong f r V U hUV gV₂ g₂ hg₂ D'
  let E := A.pullbackAlong φ hφ
  have inside : E.SupportedIn U :=
    (extendAlong_supportedIn f r V U hUV gV₂ g₂ hg₂ D').pullbackAlong φ hφ
  have square := isPullback_mapOnProdOver_resProdMap f V U hUV hg₁ hg₂ φ hφV hφ
  have localEq : D'.pullbackAlong φ hφV = restrictAlong f r V U hUV gV₁ g₁ hg₁ E inside := by
    apply RelEffCartierDiv.ext
    change D'.I.comap (mapOnProdOver (f.resLE V U hUV) φ hφV) =
      ((D'.I.map (resProdMap f V U hUV gV₂ g₂ hg₂)).comap (mapOnProdOver f φ hφ)).comap
        (resProdMap f V U hUV gV₁ g₁ hg₁)
    rw [← Scheme.IdealSheafData.comap_comp, ← square.w, Scheme.IdealSheafData.comap_comp,
      comap_map_of_closed_image]
  rw [localEq]
  exact extendAlong_restrictAlong f r V U hUV gV₁ g₁ hg₁ E inside

include hUV in
lemma range_subset_of_supportedIn {g : T ⟶ S} (D : RelEffCartierDiv f r g)
    (hD : D.SupportedIn U) (hr : 0 < r) : Set.range g ⊆ Set.range V.ι := by
  have := D.isFinite
  have := D.flat
  have := D.locallyOfFinitePresentation
  have cover : Surjective (D.I.subschemeι ≫ pullback.snd f g) :=
    (Scheme.Hom.one_le_finrank_iff_surjective _).mp
      (fun t => by rw [D.finrank_eq]; exact hr)
  have image : Set.range (D.I.subschemeι ≫ pullback.snd f g ≫ g) = Set.range g := by
    rw [← Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp, cover.surj.range_comp]
  rw [← image, ← pullback.condition, Scheme.Opens.range_ι, Set.range_subset_iff]
  intro z
  exact hUV (hD (D.I.range_subschemeι.le (Set.mem_range_self z)))

end AlgebraicGeometry.RelEffCartierDiv
