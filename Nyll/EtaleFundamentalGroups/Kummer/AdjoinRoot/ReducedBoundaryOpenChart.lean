/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
public import Nyll.SchemeTheory.Modules.Sections.AffineRestriction

/-! # The actual affine charts of a reduced inverse image -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The defining ideal on an affine open pulls back along its actual
spectrum presentation by the canonical global-sections isomorphism. -/
theorem ideal_comap_fromSpec_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) (hU : IsAffineOpen U) :
    (I.comap hU.fromSpec).ideal ⟨⊤, isAffineOpen_top (Spec Γ(X, U))⟩ =
      (I.ideal ⟨U, hU⟩).map (Scheme.ΓSpecIso Γ(X, U)).inv.hom := by
  rw [Stacks.IdealSheaf.ideal_comap_appLE I hU.fromSpec ⟨U, hU⟩
    ⟨⊤, isAffineOpen_top (Spec Γ(X, U))⟩ hU.fromSpec_preimage_self.ge,
    Scheme.Modules.fromSpec_appLE_top U hU]

private theorem radical_comap_openImmersion
    {Z X : Scheme.{u}} (I : X.IdealSheafData) (j : Z ⟶ X) [IsOpenImmersion j] :
    I.radical.comap j = (I.comap j).radical := by
  ext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.radical_ideal,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.comap_radical]

/-- Given the ideal in the original affine chart, its radical quotient is
the actual pullback of the reduced subscheme along the chart immersion. -/
theorem exists_isPullback_radicalSubscheme_quotientChart
    {A : CommRingCat.{u}} {X : Scheme.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (J : Ideal A)
    (hJ : (I.comap j).ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ =
      J.map (Scheme.ΓSpecIso A).inv.hom) :
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J.radical))
    ∃ v : Spec (.of (A ⧸ J.radical)) ⟶ I.radical.subscheme,
      IsPullback q v j I.radical.subschemeι := by
  intro q
  let Q := CommRingCat.ofHom (Ideal.Quotient.mk J.radical)
  let : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective Q Ideal.Quotient.mk_surjective
  let U : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top (Spec A)⟩
  let γ := (Scheme.ΓSpecIso A).inv.hom
  have hTop : q.ker.ideal U = (I.radical.comap j).ideal U := by
    rw [radical_comap_openImmersion, Scheme.IdealSheafData.radical_ideal, hJ]
    have hqTop : q.ker.ideal U = RingHom.ker q.appTop.hom := by
      rw [Scheme.ker_of_isAffine, Scheme.IdealSheafData.ofIdealTop_ideal]
      simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
        Ideal.map_id, U]
    rw [hqTop]
    change RingHom.ker (Spec.map Q).appTop.hom = (J.map γ).radical
    rw [Scheme.ker_Spec_map_appTop Q]
    change (RingHom.ker (Ideal.Quotient.mk J.radical)).map γ = (J.map γ).radical
    rw [Ideal.mk_ker]
    have hinj : Function.Injective γ :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).injective
    have hγ : RingHom.ker γ ≤ J :=
      ((RingHom.injective_iff_ker_eq_bot γ).mp hinj).le.trans bot_le
    exact Ideal.map_radical_of_surjective
      ((Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.surjective) hγ
  let F := I.radical.comap j
  have hker : q.ker = F := Scheme.IdealSheafData.ext_of_isAffine hTop
  let e₀ : q.ker.subscheme ≅ F.subscheme :=
    ⟨Scheme.IdealSheafData.inclusion hker.ge, Scheme.IdealSheafData.inclusion hker.le,
      by simp only [Scheme.IdealSheafData.inclusion_comp, Scheme.IdealSheafData.inclusion_id],
      by simp only [Scheme.IdealSheafData.inclusion_comp, Scheme.IdealSheafData.inclusion_id]⟩
  let e : Spec (.of (A ⧸ J.radical)) ≅ F.subscheme := asIso q.toImage ≪≫ e₀
  have he : e.hom ≫ F.subschemeι = q := by
    simp only [e, Iso.trans_hom, asIso_hom, Category.assoc]
    change q.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge ≫ F.subschemeι = q
    rw [Scheme.IdealSheafData.inclusion_subschemeι, q.toImage_imageι]
  let E := e ≪≫ I.radical.comapIso j
  have hfst : E.hom ≫ pullback.fst j I.radical.subschemeι = q := by
    simp only [E, Iso.trans_hom, Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]
    exact he
  use E.hom ≫ pullback.snd j I.radical.subschemeι
  apply IsPullback.of_iso_pullback _ E hfst rfl
  constructor
  rw [← hfst, Category.assoc, Category.assoc, pullback.condition]

end EtaleFundamentalGroups.Kummer
