/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerRelativeOverlap
public import Nyll.SchemeTheory.Gluing.RelativeOverlap
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-! # The root algebra on the actual affine triple intersection -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open Scheme.Modules.GlueOfCocycle

namespace EtaleFundamentalGroups.Kummer

universe u

private theorem affineOpen_isoSpec_hom_restriction {X : Scheme.{u}} {U W : X.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U) :
    X.homOfLE h ≫ hU.isoSpec.hom =
      hW.isoSpec.hom ≫ Spec.map (X.presheaf.map (homOfLE h).op) := by
  apply (cancel_mono hU.fromSpec).mp
  simp only [Category.assoc, hU.isoSpec_hom_fromSpec,
    hU.map_fromSpec hW (homOfLE h).op, hW.isoSpec_hom_fromSpec, X.homOfLE_ι]

/-- The affine intersection square over a third affine open, on the original rings of sections. -/
theorem isPullback_specMap_affineOpenInf_le {X : Scheme.{u}} {U V W : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUV : IsAffineOpen (U ⊓ V)) (hUW : U ≤ W) (hVW : V ≤ W) :
    IsPullback
      (Spec.map (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op))
      (Spec.map (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op))
      (Spec.map (X.presheaf.map (homOfLE hUW).op))
      (Spec.map (X.presheaf.map (homOfLE hVW).op)) :=
  (isPullback_opens_inf_le hUW hVW).of_iso hUV.isoSpec hU.isoSpec hV.isoSpec hW.isoSpec
    (affineOpen_isoSpec_hom_restriction hU hUV inf_le_left)
    (affineOpen_isoSpec_hom_restriction hV hUV inf_le_right)
    (affineOpen_isoSpec_hom_restriction hW hU hUW)
    (affineOpen_isoSpec_hom_restriction hW hV hVW)

section Restriction

variable {R S : Type u} [CommRing R] [CommRing S]

/-- A scalar restriction with the radicand specified separately in the target. -/
noncomputable def kummerRootCoefficientMapTo (n : ℕ) (f : R →+* S) (a : R) (b : S)
    (h : f a = b) : AdjoinRoot (X ^ n - C a) →+* AdjoinRoot (X ^ n - C b) := by
  subst b
  exact kummerRootCoefficientMap n f a

theorem kummerRootCoefficientMapTo_root (n : ℕ) (f : R →+* S) (a : R) (b : S)
    (h : f a = b) :
    kummerRootCoefficientMapTo n f a b h (AdjoinRoot.root (X ^ n - C a)) =
      AdjoinRoot.root (X ^ n - C b) := by
  subst b
  exact kummerRootCoefficientMap_root n f a

theorem kummerRootCoefficientMapTo_algebraMap (n : ℕ) (f : R →+* S) (a : R) (b : S)
    (h : f a = b) (r : R) :
    kummerRootCoefficientMapTo n f a b h (algebraMap R (AdjoinRoot (X ^ n - C a)) r) =
      algebraMap S (AdjoinRoot (X ^ n - C b)) (f r) := by
  subst b
  exact kummerRootCoefficientMap_algebraMap n f a r

theorem isPullback_kummerRootCoefficientMapTo (n : ℕ) (f : R →+* S) (a : R) (b : S)
    (h : f a = b) :
    IsPullback (kummerAffineRootProjection n b)
      (Spec.map (CommRingCat.ofHom (kummerRootCoefficientMapTo n f a b h)))
      (Spec.map (CommRingCat.ofHom f)) (kummerAffineRootProjection n a) := by
  subst b
  exact isPullback_kummerAffineRootRestriction n f a

end Restriction

namespace AffineKummerChartData

variable {X : Scheme.{u}} {n : ℕ} (D : AffineKummerChartData X n)

/-- The intersection of the two base overlaps in the first chart. -/
abbrev tripleOpen (i j k : X) : X.Opens := D.overlapOpen i j ⊓ D.overlapOpen i k

/-- Restriction from the first overlap to the triple intersection. -/
abbrev tripleLeftCoefficients (i j k : X) : Γ(X, D.overlapOpen i j) →+* Γ(X, D.tripleOpen i j k) :=
  rO (inf_le_left : D.tripleOpen i j k ≤ D.overlapOpen i j)

/-- Restriction from the second overlap to the triple intersection. -/
abbrev tripleRightCoefficients (i j k : X) : Γ(X, D.overlapOpen i k) →+* Γ(X, D.tripleOpen i j k) :=
  rO (inf_le_right : D.tripleOpen i j k ≤ D.overlapOpen i k)

/-- The original first-chart radicand on the triple intersection. -/
abbrev tripleRadicand (i j k : X) : Γ(X, D.tripleOpen i j k) :=
  rO (inf_le_left.trans inf_le_left : D.tripleOpen i j k ≤ D.chartOpen i) (D.radicand i)

theorem tripleRadicand_left (i j k : X) :
    D.tripleLeftCoefficients i j k (D.overlapRadicand i j) = D.tripleRadicand i j k :=
  rO_rO _ _ (D.radicand i : Γ(X, D.chartOpen i))

theorem tripleRadicand_right (i j k : X) :
    D.tripleRightCoefficients i j k (D.overlapRadicand i k) = D.tripleRadicand i j k :=
  rO_rO _ _ (D.radicand i : Γ(X, D.chartOpen i))

variable [X.IsSeparated]

theorem tripleOpen_isAffine (i j k : X) : IsAffineOpen (D.tripleOpen i j k) :=
  (IsSeparated.isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen (terminal.from X)
    (D.overlapOpen i j) (D.overlapOpen i k)
    (D.overlap_isAffine i j) (D.overlap_isAffine i k)).1

/-- The root scheme on the triple intersection in the frame of the first chart. -/
noncomputable abbrev tripleRoot (i j k : X) : Scheme.{u} :=
  Spec (.of (AdjoinRoot (Polynomial.X ^ n - C (D.tripleRadicand i j k))))

/-- The actual morphism from the triple root scheme to the first overlap scheme. -/
noncomputable abbrev tripleToLeft (i j k : X) : D.tripleRoot i j k ⟶ (D.pair (i, j)).left :=
  Spec.map (CommRingCat.ofHom (kummerRootCoefficientMapTo n (D.tripleLeftCoefficients i j k)
    (D.overlapRadicand i j) (D.tripleRadicand i j k) (D.tripleRadicand_left i j k)))

/-- The actual morphism from the triple root scheme to the second overlap scheme. -/
noncomputable abbrev tripleToRight (i j k : X) : D.tripleRoot i j k ⟶ (D.pair (i, k)).left :=
  Spec.map (CommRingCat.ofHom (kummerRootCoefficientMapTo n (D.tripleRightCoefficients i j k)
    (D.overlapRadicand i k) (D.tripleRadicand i j k) (D.tripleRadicand_right i j k)))

private theorem tripleRoot_commutes (i j k : X) :
    D.tripleToLeft i j k ≫ (D.inclusion i j).left =
      D.tripleToRight i j k ≫ (D.inclusion i k).left := by
  let ai : Γ(X, D.chartOpen i) := D.radicand i
  let f := D.leftCoefficients i j
  let g := D.leftCoefficients i k
  let F := kummerRootCoefficientMapTo n (D.tripleLeftCoefficients i j k)
    (D.overlapRadicand i j) (D.tripleRadicand i j k) (D.tripleRadicand_left i j k)
  let G := kummerRootCoefficientMapTo n (D.tripleRightCoefficients i j k)
    (D.overlapRadicand i k) (D.tripleRadicand i j k) (D.tripleRadicand_right i j k)
  let T := AdjoinRoot (Polynomial.X ^ n - C (D.tripleRadicand i j k))
  have hMap : F.comp (kummerRootCoefficientMap n f ai) =
      G.comp (kummerRootCoefficientMap n g ai) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro r
      change F (kummerRootCoefficientMap n f ai (algebraMap Γ(X, D.chartOpen i) _ r)) =
        G (kummerRootCoefficientMap n g ai (algebraMap Γ(X, D.chartOpen i) _ r))
      rw [kummerRootCoefficientMap_algebraMap, kummerRootCoefficientMap_algebraMap]
      have hF := kummerRootCoefficientMapTo_algebraMap n (D.tripleLeftCoefficients i j k)
        (D.overlapRadicand i j) (D.tripleRadicand i j k) (D.tripleRadicand_left i j k) (f r)
      have hG := kummerRootCoefficientMapTo_algebraMap n (D.tripleRightCoefficients i j k)
        (D.overlapRadicand i k) (D.tripleRadicand i j k) (D.tripleRadicand_right i j k) (g r)
      have hCoefficients : D.tripleLeftCoefficients i j k (f r) =
          D.tripleRightCoefficients i j k (g r) :=
        (rO_rO _ _ r).trans (rO_rO _ _ r).symm
      exact hF.trans ((congrArg (algebraMap Γ(X, D.tripleOpen i j k) T) hCoefficients).trans
        hG.symm)
    · change F (kummerRootCoefficientMap n f ai (AdjoinRoot.root (Polynomial.X ^ n - C ai))) =
        G (kummerRootCoefficientMap n g ai (AdjoinRoot.root (Polynomial.X ^ n - C ai)))
      rw [kummerRootCoefficientMap_root, kummerRootCoefficientMap_root]
      have hF := kummerRootCoefficientMapTo_root n (D.tripleLeftCoefficients i j k)
        (D.overlapRadicand i j) (D.tripleRadicand i j k) (D.tripleRadicand_left i j k)
      have hG := kummerRootCoefficientMapTo_root n (D.tripleRightCoefficients i j k)
        (D.overlapRadicand i k) (D.tripleRadicand i j k) (D.tripleRadicand_right i j k)
      exact hF.trans hG.symm
  change Spec.map (CommRingCat.ofHom F) ≫
      Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n f ai)) =
    Spec.map (CommRingCat.ofHom G) ≫ Spec.map (CommRingCat.ofHom (kummerRootCoefficientMap n g ai))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h)) hMap

/-- Both restriction maps on the actual triple root scheme form the pullback
of the two original overlap maps over their first chart. -/
theorem isPullback_tripleRoot (i j k : X) :
    IsPullback (D.tripleToLeft i j k) (D.tripleToRight i j k)
      (D.inclusion i j).left (D.inclusion i k).left := by
  let f := D.leftCoefficients i j
  let g := D.leftCoefficients i k
  let f' := D.tripleLeftCoefficients i j k
  let g' := D.tripleRightCoefficients i j k
  let a : Γ(X, D.chartOpen i) := D.radicand i
  let q := kummerAffineRootProjection n (D.tripleRadicand i j k)
  let qj : (D.pair (i, j)).left ⟶ Spec Γ(X, D.overlapOpen i j) :=
    kummerAffineRootProjection n (D.overlapRadicand i j)
  let qk : (D.pair (i, k)).left ⟶ Spec Γ(X, D.overlapOpen i k) :=
    kummerAffineRootProjection n (D.overlapRadicand i k)
  have hBase : IsPullback (Spec.map (CommRingCat.ofHom f')) (Spec.map (CommRingCat.ofHom g'))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g)) :=
    isPullback_specMap_affineOpenInf_le (D.overlap_isAffine i j) (D.overlap_isAffine i k)
      (D.chart_isAffine i) (D.tripleOpen_isAffine i j k) inf_le_left inf_le_left
  have hTop : IsPullback q (D.tripleToLeft i j k) (Spec.map (CommRingCat.ofHom f')) qj :=
    isPullback_kummerRootCoefficientMapTo n f' _ _ (D.tripleRadicand_left i j k)
  have hTopRight : IsPullback q (D.tripleToRight i j k) (Spec.map (CommRingCat.ofHom g')) qk :=
    isPullback_kummerRootCoefficientMapTo n g' _ _ (D.tripleRadicand_right i j k)
  have hBot : IsPullback (D.inclusion i k).left qk (D.projection i)
      (Spec.map (CommRingCat.ofHom g)) :=
    (isPullback_kummerAffineRootRestriction n g a).flip
  have hSide : qj ≫ Spec.map (CommRingCat.ofHom f) = (D.inclusion i j).left ≫ D.projection i :=
    (isPullback_kummerAffineRootRestriction n f a).w
  have hOuter : IsPullback (D.tripleToLeft i j k) (D.tripleToRight i j k ≫ qk)
      ((D.inclusion i j).left ≫ D.projection i) (Spec.map (CommRingCat.ofHom g)) :=
    (congrArg₂ (fun s t ↦ IsPullback (D.tripleToLeft i j k) s t (Spec.map (CommRingCat.ofHom g)))
      hTopRight.w hSide).mp (hTop.flip.paste_vert hBase)
  exact hOuter.of_bot (D.tripleRoot_commutes i j k) hBot

/-- Comparison to the native pullback in the category of schemes over the base. -/
noncomputable def tripleRootIso (i j k : X) :
    D.tripleRoot i j k ≅ (pullback (D.inclusion i j) (D.inclusion i k)).left :=
  (D.isPullback_tripleRoot i j k).isoPullback ≪≫
    (PreservesPullback.iso (Over.forget X) (D.inclusion i j) (D.inclusion i k)).symm

theorem tripleRootIso_hom_fst (i j k : X) :
    (D.tripleRootIso i j k).hom ≫ (pullback.fst (D.inclusion i j) (D.inclusion i k)).left =
      D.tripleToLeft i j k := by
  let e := PreservesPullback.iso (Over.forget X) (D.inclusion i j) (D.inclusion i k)
  let h := D.isPullback_tripleRoot i j k
  let p := (Over.forget X).map (pullback.fst (D.inclusion i j) (D.inclusion i k))
  change (h.isoPullback.hom ≫ e.inv) ≫ p = D.tripleToLeft i j k
  calc
    (h.isoPullback.hom ≫ e.inv) ≫ p = h.isoPullback.hom ≫ e.inv ≫ p :=
      Category.assoc _ _ _
    _ = h.isoPullback.hom ≫ pullback.fst (D.inclusion i j).left (D.inclusion i k).left :=
      congrArg (fun f ↦ h.isoPullback.hom ≫ f)
        (PreservesPullback.iso_inv_fst (Over.forget X) (D.inclusion i j) (D.inclusion i k))
    _ = D.tripleToLeft i j k := h.isoPullback_hom_fst

theorem tripleRootIso_hom_snd (i j k : X) :
    (D.tripleRootIso i j k).hom ≫ (pullback.snd (D.inclusion i j) (D.inclusion i k)).left =
      D.tripleToRight i j k := by
  let e := PreservesPullback.iso (Over.forget X) (D.inclusion i j) (D.inclusion i k)
  let h := D.isPullback_tripleRoot i j k
  let p := (Over.forget X).map (pullback.snd (D.inclusion i j) (D.inclusion i k))
  change (h.isoPullback.hom ≫ e.inv) ≫ p = D.tripleToRight i j k
  calc
    (h.isoPullback.hom ≫ e.inv) ≫ p = h.isoPullback.hom ≫ e.inv ≫ p :=
      Category.assoc _ _ _
    _ = h.isoPullback.hom ≫ pullback.snd (D.inclusion i j).left (D.inclusion i k).left :=
      congrArg (fun f ↦ h.isoPullback.hom ≫ f)
        (PreservesPullback.iso_inv_snd (Over.forget X) (D.inclusion i j) (D.inclusion i k))
    _ = D.tripleToRight i j k := h.isoPullback_hom_snd

end AffineKummerChartData

end EtaleFundamentalGroups.Kummer
