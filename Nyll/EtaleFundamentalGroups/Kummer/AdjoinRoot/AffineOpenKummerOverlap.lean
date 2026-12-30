/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.AffineRootFrameOverlap
public import Nyll.SchemeTheory.Affine.SeparatedIntersections

/-! # Kummer root charts on actual affine open intersections -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The spectra of the three rings of sections give the original pullback
of the two affine open subschemes. -/
theorem isPullback_specMap_affineOpenInf {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : IsAffineOpen (U ⊓ V)) :
    IsPullback
      (Spec.map (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op))
      (Spec.map (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op))
      hU.fromSpec hV.fromSpec := by
  apply (isPullback_opens_inf U V).of_iso hUV.isoSpec hU.isoSpec hV.isoSpec (Iso.refl X)
  · apply (cancel_mono hU.fromSpec).mp
    simp only [Category.assoc, hU.isoSpec_hom_fromSpec,
      hU.map_fromSpec hUV (homOfLE (inf_le_left : U ⊓ V ≤ U)).op,
      hUV.isoSpec_hom_fromSpec, X.homOfLE_ι]
  · apply (cancel_mono hV.fromSpec).mp
    simp only [Category.assoc, hV.isoSpec_hom_fromSpec,
      hV.map_fromSpec hUV (homOfLE (inf_le_right : U ⊓ V ≤ V)).op,
      hUV.isoSpec_hom_fromSpec, X.homOfLE_ι]
  · simp only [Iso.refl_hom, Category.comp_id, hU.isoSpec_hom_fromSpec]
  · simp only [Iso.refl_hom, Category.comp_id, hV.isoSpec_hom_fromSpec]

/-- The affine root charts on two opens of a separated scheme use its
actual affine intersection, with the specified change of frame on it. -/
theorem isPullback_kummerAffineOpenOverlap {X : Scheme.{u}} [X.IsSeparated]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (n : ℕ) (a : Γ(X, U)) (b : Γ(X, V)) :
    let f := (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom
    let g := (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom
    ∀ (w : Γ(X, U ⊓ V)ˣ) (h : g b = (w : Γ(X, U ⊓ V)) ^ n * f a),
      let q := kummerAffineRootProjection n (f a)
      let e := kummerAffineRootOverlapTransition n (f a) (g b) w h
      IsPullback (kummerAffineRootRestriction n f a)
        (q ≫ Spec.map (CommRingCat.ofHom g))
        (kummerAffineRootProjection n a ≫ hU.fromSpec) hV.fromSpec ∧
      IsPullback (e.hom ≫ kummerAffineRootRestriction n g b)
        (q ≫ Spec.map (CommRingCat.ofHom f))
        (kummerAffineRootProjection n b ≫ hV.fromSpec) hU.fromSpec := by
  intro f g w h q e
  have hUV : IsAffineOpen (U ⊓ V) :=
    (IsSeparated.isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen
      (terminal.from X) U V hU hV).1
  have hBase : IsPullback (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom g)) hU.fromSpec hV.fromSpec :=
    isPullback_specMap_affineOpenInf hU hV hUV
  exact isPullback_kummerAffineRootOverlap n f g a b w h hU.fromSpec hV.fromSpec hBase

end EtaleFundamentalGroups.Kummer
