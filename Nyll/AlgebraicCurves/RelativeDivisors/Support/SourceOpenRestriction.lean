/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Transport of finite flat divisor families along open inclusions -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.RelEffCartierDiv

section Transport

variable {C S X B T : Scheme.{u}} {c : C ⟶ S} {t : T ⟶ S}
    {x : X ⟶ B} {b : T ⟶ B} {n : ℕ}

/-- All conditions on a divisor depend only on its closed subscheme over T. -/
def transportIdeal (D : RelEffCartierDiv c n t) (x : X ⟶ B) (b : T ⟶ B)
    (J : (pullback x b).IdealSheafData) (e : J.subscheme ≅ D.I.subscheme)
    (over : J.subschemeι ≫ pullback.snd x b = e.hom ≫ D.I.subschemeι ≫ pullback.snd c t) :
    RelEffCartierDiv x n b := by
  have := D.isFinite
  have := D.flat
  have := D.locallyOfFinitePresentation
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · rw [over]
    infer_instance
  · rw [over]
    infer_instance
  · rw [over]
    infer_instance
  · intro z
    rw [over, Scheme.Hom.finrank_comp_left_of_isIso]
    exact D.finrank_eq z

theorem isIso_snd_of_support_in_range {Y Z : Scheme.{u}} (I : Y.IdealSheafData)
    (j : Z ⟶ Y) [IsOpenImmersion j] (inside : (I.support : Set Y) ⊆ Set.range j) :
    IsIso (pullback.snd j I.subschemeι) := by
  have sq := IsOpenImmersion.isPullback_lift_id I.subschemeι j
    (I.range_subschemeι.le.trans inside)
  rw [← sq.isoPullback_inv_snd]
  infer_instance

/-- Restrict on any open product comparison that contains the entire support. -/
def restrictAcross (D : RelEffCartierDiv c n t) (x : X ⟶ B) (b : T ⟶ B)
    (j : pullback x b ⟶ pullback c t) [IsOpenImmersion j]
    (snd : j ≫ pullback.snd c t = pullback.snd x b)
    (inside : (D.I.support : Set ↥(pullback c t)) ⊆ Set.range j) :
    RelEffCartierDiv x n b := by
  let lift := D.I.exists_iso_subscheme_comap_of_support_subset_range j inside
  refine transportIdeal D x b (D.I.comap j) lift.choose ?_
  exact (congrArg ((D.I.comap j).subschemeι ≫ ·) snd.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.snd c t) lift.choose_spec.symm).trans (Category.assoc _ _ _)))

/-- A map between products over a monic change of base is cartesian over the first factor. -/
theorem sourceComparison_isPullback (i : X ⟶ C) (k : B ⟶ S) [Mono k]
    (hc : x ≫ k = i ≫ c) (ht : b ≫ k = t)
    (j : pullback x b ⟶ pullback c t) [Mono j]
    (fst : j ≫ pullback.fst c t = pullback.fst x b ≫ i)
    (snd : j ≫ pullback.snd c t = pullback.snd x b) :
    IsPullback j (pullback.fst x b) (pullback.fst c t) i := by
  refine IsPullback.mk' fst (fun _ _ _ h _ => (cancel_mono j).mp h) ?_
  intro A p q eq
  have agree : q ≫ x = (p ≫ pullback.snd c t) ≫ b := by
    apply (cancel_mono k).mp
    rw [Category.assoc, hc, ← Category.assoc, ← eq, Category.assoc, pullback.condition,
      Category.assoc, ht, Category.assoc]
  refine ⟨pullback.lift q (p ≫ pullback.snd c t) agree, ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, fst, ← Category.assoc, pullback.lift_fst, eq]
  · rw [Category.assoc, snd, pullback.lift_snd]

theorem sourceComparison_range (i : X ⟶ C) (k : B ⟶ S) [Mono k]
    (hc : x ≫ k = i ≫ c) (ht : b ≫ k = 𝟙 T ≫ t) :
    Set.range (pullback.map x b c t i (𝟙 T) k hc ht) =
      pullback.fst c t ⁻¹' Set.range i := by
  rw [Scheme.Pullback.range_map, Set.range_eq_univ.mpr (𝟙 T : T ⟶ T).surjective,
    Set.preimage_univ, Set.inter_univ]

end Transport

variable {C S : Scheme.{u}} (c : C ⟶ S) (U : C.Opens)

/-- Inclusion of the product over the open part of the curve. -/
def openProdMap {T : Scheme.{u}} (t : T ⟶ S) :
    pullback (U.ι ≫ c) t ⟶ pullback c t :=
  pullback.map _ _ _ _ U.ι (𝟙 T) (𝟙 S) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

instance {T : Scheme.{u}} (t : T ⟶ S) : IsOpenImmersion (openProdMap c U t) := by
  unfold openProdMap
  infer_instance

@[reassoc] theorem openProdMap_fst {T : Scheme.{u}} (t : T ⟶ S) :
    openProdMap c U t ≫ pullback.fst c t = pullback.fst (U.ι ≫ c) t ≫ U.ι :=
  pullback.lift_fst _ _ _

@[reassoc] theorem openProdMap_snd {T : Scheme.{u}} (t : T ⟶ S) :
    openProdMap c U t ≫ pullback.snd c t = pullback.snd (U.ι ≫ c) t :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem isPullback_openProdMap {T : Scheme.{u}} (t : T ⟶ S) :
    IsPullback (openProdMap c U t) (pullback.fst (U.ι ≫ c) t)
      (pullback.fst c t) U.ι :=
  sourceComparison_isPullback U.ι (𝟙 S) (Category.comp_id _) (Category.comp_id t)
    (openProdMap c U t) (openProdMap_fst c U t) (openProdMap_snd c U t)

theorem range_openProdMap {T : Scheme.{u}} (t : T ⟶ S) :
    Set.range (openProdMap c U t) = (pullback.fst c t) ⁻¹' (U : Set C) := by
  rw [openProdMap, sourceComparison_range, Scheme.Opens.range_ι]

theorem isIso_pullback_snd_openProdMap {T : Scheme.{u}} {t : T ⟶ S} {n : ℕ}
    (E : RelEffCartierDiv c n t) (hE : E.SupportedIn U) :
    IsIso (pullback.snd (openProdMap c U t) E.I.subschemeι) :=
  isIso_snd_of_support_in_range E.I _ (by rw [range_openProdMap]; exact hE)

/-- Restriction keeps the test scheme and degree fixed. -/
def restrictToOpen {T : Scheme.{u}} {t : T ⟶ S} {n : ℕ}
    (E : RelEffCartierDiv c n t) (hE : E.SupportedIn U) :
    RelEffCartierDiv (U.ι ≫ c) n t :=
  restrictAcross E (U.ι ≫ c) t (openProdMap c U t) (openProdMap_snd c U t)
    (by rw [range_openProdMap]; exact hE)

/-- Restriction retains the entire pulled-back defining ideal. -/
theorem restrictToOpen_I {T : Scheme.{u}} {t : T ⟶ S} {n : ℕ}
    (E : RelEffCartierDiv c n t) (hE : E.SupportedIn U) :
    (restrictToOpen c U E hE).I = E.I.comap (openProdMap c U t) := rfl

/-- The open inclusions commute with changes of the test scheme. -/
theorem openProdMap_naturality {T T' : Scheme.{u}} {t : T ⟶ S} {t' : T' ⟶ S}
    (f : T' ⟶ T) (hf : f ≫ t = t') :
    mapOnProdOver (U.ι ≫ c) f hf ≫ openProdMap c U t =
      openProdMap c U t' ≫ mapOnProdOver c f hf := by
  apply pullback.hom_ext
  · simp only [Category.assoc, openProdMap_fst, mapOnProdOver_fst_assoc,
      mapOnProdOver_fst]
  · simp only [Category.assoc, openProdMap_snd, openProdMap_snd_assoc,
      mapOnProdOver_snd]

/-- Full divisor ideals commute with arbitrary base change under open restriction. -/
theorem restrictToOpen_pullbackAlong {T T' : Scheme.{u}} {t : T ⟶ S} {t' : T' ⟶ S}
    {n : ℕ} (E : RelEffCartierDiv c n t) (hE : E.SupportedIn U)
    (f : T' ⟶ T) (hf : f ≫ t = t') :
    restrictToOpen c U (E.pullbackAlong f hf) (hE.pullbackAlong f hf) =
      (restrictToOpen c U E hE).pullbackAlong f hf := by
  apply RelEffCartierDiv.ext
  change (E.I.comap (mapOnProdOver c f hf)).comap (openProdMap c U t') =
    (E.I.comap (openProdMap c U t)).comap (mapOnProdOver (U.ι ≫ c) f hf)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    openProdMap_naturality]

end AlgebraicGeometry.RelEffCartierDiv
