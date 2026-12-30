/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Tactic.CategoryTheory.Reassoc

/-! # The quotient cocycle via Cartesian restriction

Lift each path around a triple overlap using the universal property of
restriction. Both lifts have the same image in the ambient scheme, so
they agree by monicity. The restricted quotient map detects equality.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.QuotGlue

/-- Switch the order of restriction and project onto the second open. -/
noncomputable def switch {Y : Scheme.{u}} (U V : Y.Opens) :
    (U.ι ⁻¹ᵁ V).toScheme ⟶ V.toScheme :=
  (Y.restrictRestrictComm U V).hom ≫ (V.ι ⁻¹ᵁ U).ι

@[reassoc]
theorem switch_ι {Y : Scheme.{u}} (U V : Y.Opens) :
    switch U V ≫ V.ι = (U.ι ⁻¹ᵁ V).ι ≫ U.ι := by
  rw [switch, Category.assoc]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Two ways of passing from the first quotient chart to the third agree. -/
theorem overlap_cocycle
    {I : Type v} {X : Scheme.{u}}
    (W : I → X.Opens) (Y : I → Scheme.{u})
    (p : ∀ i, (W i).toScheme ⟶ Y i)
    (V : ∀ i, I → (Y i).Opens)
    (eX : ∀ i j, (p i ⁻¹ᵁ V i j : Scheme.{u}) ≅ (p j ⁻¹ᵁ V j i : Scheme.{u}))
    (φ : ∀ i j, (V i j : Scheme.{u}) ≅ (V j i : Scheme.{u}))
    (_hpreimage : ∀ i j, p i ⁻¹ᵁ V i j = (W i).ι ⁻¹ᵁ W j)
    (heX : ∀ i j, (eX i j).hom ≫ Scheme.Opens.ι _ ≫ (W j).ι =
      Scheme.Opens.ι _ ≫ (W i).ι)
    (hφ : ∀ i j, (p i ∣_ V i j) ≫ (φ i j).hom = (eX i j).hom ≫ (p j ∣_ V j i))
    (hepi : ∀ i j (O : (V i j : Scheme.{u}).Opens), Epi ((p i ∣_ V i j) ∣_ O))
    (hinter : ∀ i j k, (V i j).ι ⁻¹ᵁ V i k ≤
      (φ i j).hom ⁻¹ᵁ ((V j i).ι ⁻¹ᵁ V j k))
    (x y z : I) :
    ((φ x y).hom.resLE ((V y x).ι ⁻¹ᵁ (V y z))
        ((V x y).ι ⁻¹ᵁ (V x z)) (hinter x y z) ≫
      ((Y y).restrictRestrictComm (V y x)
          (V y z)).hom ≫
        ((V y z).ι ⁻¹ᵁ (V y x)).ι ≫
          (φ y z).hom ≫ (V z y).ι) =
    ((Y x).restrictRestrictComm (V x y)
        (V x z)).hom ≫
      ((V x z).ι ⁻¹ᵁ (V x y)).ι ≫
        (φ x z).hom ≫ (V z x).ι := by
  have route {T : Scheme.{u}} (i : I) (r : T ⟶ (W i).toScheme) (s : T ⟶ (V i z).toScheme)
      (h : s ≫ (V i z).ι = r ≫ p i) :
      ∃ t : T ⟶ (W z).toScheme,
        t ≫ (W z).ι = r ≫ (W i).ι ∧ s ≫ (φ i z).hom ≫ (V z i).ι = t ≫ p z := by
    have sq := isPullback_morphismRestrict (p i) (V i z)
    let d := sq.lift s r h
    have fst : d ≫ (p i ∣_ V i z) = s := sq.lift_fst _ _ _
    have snd : d ≫ (p i ⁻¹ᵁ V i z).ι = r := sq.lift_snd _ _ _
    refine ⟨d ≫ (eX i z).hom ≫ (p z ⁻¹ᵁ V z i).ι, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, heX, reassoc_of% snd]
    · rw [← fst, Category.assoc, reassoc_of% (hφ i z), morphismRestrict_ι,
        Category.assoc, Category.assoc]
  let O := (V x y).ι ⁻¹ᵁ V x z
  let q := (p x ∣_ V x y) ∣_ O
  let j := ((p x ∣_ V x y) ⁻¹ᵁ O).ι
  let r := j ≫ (p x ⁻¹ᵁ V x y).ι
  let s := j ≫ (eX x y).hom ≫ (p y ⁻¹ᵁ V y x).ι
  let a := switch (V x y) (V x z)
  let b := (φ x y).hom.resLE ((V y x).ι ⁻¹ᵁ V y z) O (hinter x y z) ≫
    switch (V y x) (V y z)
  have hq : q ≫ O.ι = j ≫ (p x ∣_ V x y) := morphismRestrict_ι _ _
  have ha : (q ≫ a) ≫ (V x z).ι = r ≫ p x := by
    unfold a r
    rw [Category.assoc, switch_ι, reassoc_of% hq, morphismRestrict_ι, Category.assoc]
  have hb : (q ≫ b) ≫ (V y z).ι = s ≫ p y := by
    unfold b s
    rw [Category.assoc, Category.assoc, switch_ι, Scheme.Hom.resLE_comp_ι_assoc,
      reassoc_of% hq, reassoc_of% (hφ x y), morphismRestrict_ι, Category.assoc, Category.assoc]
  obtain ⟨u, hu, eu⟩ := route x r _ ha
  obtain ⟨v, hv, ev⟩ := route y s _ hb
  have uv : u = v := by
    apply (cancel_mono (W z).ι).mp
    rw [hu, hv]
    unfold r s
    rw [Category.assoc, Category.assoc, Category.assoc, heX]
  have : Epi q := hepi x y O
  apply (cancel_epi q).mp
  rw [uv] at eu
  have e := ev.trans eu.symm
  simp only [a, b, switch, Category.assoc] at e
  exact e

end AlgebraicGeometry.Scheme.QuotGlue
