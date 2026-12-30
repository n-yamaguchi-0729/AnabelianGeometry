/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.GenericNormalizationBoundaryGluing

/-! # Coordinates on the canonical affine open of a section chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

/-- A cartesian section chart yields the coordinate on the canonical affine open. -/
theorem hasBoundarySectionCoordinate_of_chart
    {B A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec B)
    (I : X.IdealSheafData) {x : X} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (hx : x ∈ Set.range j) (g : B[X] →+* A) (hg : g.Etale)
    (hbase : j ≫ f = Spec.map (CommRingCat.ofHom (g.comp C)))
    (q : A ⟶ B) (v : Spec B ⟶ I.subscheme)
    (hsec : v ≫ I.subschemeι ≫ f = 𝟙 _)
    (hsquare : IsPullback (Spec.map q) v j I.subschemeι)
    (hq : RingHom.ker q.hom = Ideal.span {g Polynomial.X}) :
    hasBoundarySectionCoordinate f I x := by
  let U := j.opensRange
  let hU : IsAffineOpen U := isAffineOpen_opensRange j
  let R := Γ(X, U)
  let eJ := IsOpenImmersion.isoOfRangeEq j hU.fromSpec (by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hU.opensRange_fromSpec])
  have hj : eJ.hom ≫ hU.fromSpec = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hj' : eJ.inv ≫ j = hU.fromSpec := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  let e : R ≅ A :=
    ⟨Spec.preimage eJ.hom, Spec.preimage eJ.inv,
      by rw [← Spec.preimage_comp, eJ.inv_hom_id, Spec.preimage_id],
      by rw [← Spec.preimage_comp, eJ.hom_inv_id, Spec.preimage_id]⟩
  let g' := e.inv.hom.comp g
  let q' := e.hom ≫ q
  have hg' : g'.Etale :=
    RingHom.Etale.respectsIso.1 g e.symm.commRingCatIsoToRingEquiv hg
  have hbase' : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (g'.comp C)) := by
    rw [← hj', Category.assoc, hbase, ← Spec.map_preimage eJ.inv, ← Spec.map_comp]
    rfl
  have hbaseSection : CommRingCat.ofHom (g'.comp C) ≫ q' = 𝟙 B := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hbase']
    have hq' : Spec.map q' = Spec.map q ≫ eJ.hom := by
      simp only [Spec.map_comp, Spec.map_preimage, q', e]
    rw [hq', Category.assoc, ← Category.assoc eJ.hom, hj,
      ← Category.assoc, hsquare.w, Category.assoc, hsec]
    exact (Spec.map_id B).symm
  have hq' : RingHom.ker q'.hom = Ideal.span {g' Polynomial.X} := by
    change RingHom.ker (q.hom.comp e.hom.hom) = _
    rw [← RingHom.comap_ker, hq]
    change (Ideal.span {g Polynomial.X}).comap (e.commRingCatIsoToRingEquiv : R →+* A) = _
    refine (Ideal.map_symm (I := Ideal.span {g Polynomial.X})
      e.commRingCatIsoToRingEquiv).symm.trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hs : IsPullback (Spec.map q') v hU.fromSpec I.subschemeι :=
    hsquare.of_iso (Iso.refl _) eJ (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Spec.map_comp, Spec.map_preimage, Category.id_comp, q', e])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using hj.symm)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  have hIdeal : I.ideal ⟨U, hU⟩ = Ideal.span {g' Polynomial.X} := by
    have hp : (Spec.map q').ker = I.comap hU.fromSpec := by
      rw [Scheme.IdealSheafData.comap, ← Scheme.Hom.ker_comp_of_isIso hs.isoPullback.hom,
        hs.isoPullback_hom_fst]
    let V : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have htop : (Spec.map q').ker.ideal V = RingHom.ker (Spec.map q').appTop.hom := by
      rw [Scheme.ker_of_isAffine, Scheme.IdealSheafData.ofIdealTop_ideal]
      simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
        Ideal.map_id, V]
    have hcompare := congrArg (fun K : (Spec R).IdealSheafData => K.ideal V) hp
    rw [htop, Scheme.ker_Spec_map_appTop, hq', ideal_comap_fromSpec_top I U hU] at hcompare
    let γ := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
    have h := congrArg (Ideal.map γ.symm.toRingHom) hcompare.symm
    exact (Ideal.map_of_equiv γ).symm.trans (h.trans (Ideal.map_of_equiv γ))
  refine ⟨U, hU, hx, g', hg', hbase', hIdeal, ?_⟩
  let : Algebra B R := (g'.comp C).toAlgebra
  refine ⟨{ __ := q'.hom, commutes' := ?_ }, hq'⟩
  intro b
  exact congrArg (fun k : B ⟶ B => k.hom b) hbaseSection

end EtaleFundamentalGroups.Kummer
