/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.Ext
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.AlgebraicGeometry.Fiber
import Nyll.SchemeTheory.Morphisms.AppLECongr
import Nyll.SchemeTheory.Affine.SectionsOnAffineOpens
import Nyll.SchemeTheory.Affine.FlatBaseChangeAffinization
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.IsIsoAppTop
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected

/-! # Global sections of proper schemes over fields -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The structure morphism of a proper integral scheme over an algebraically closed field
induces a bijection on global sections. -/
theorem bijective_algebraMap_appTop_of_isProper_of_isIntegral
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [IsProper fX] [IsIntegral X] :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom := by
  let : Nonempty (⊤ : X.Opens) := Nonempty.map (fun x : X => ⟨x, trivial⟩) inferInstance
  let : IsDomain Γ(X, ⊤) := IsIntegral.component_integral ⊤
  exact IsAlgClosed.ringHom_bijective_of_isIntegral _
    (Stacks.AlgebraicGeometry.ProperGeomConnected.isIntegral_toSpecΓ_algebraMap fX)

/-- A proper geometrically reduced and geometrically connected scheme over a field
has the same global sections as the spectrum of its base field. -/
theorem bijective_appTop_of_isProper_of_geometricallyReduced_of_geometricallyConnected
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsProper f] [GeometricallyReduced f] [GeometricallyConnected f] :
    Function.Bijective f.appTop := by
  let : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper k f
  let : IsIso f.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of k)).inv _
  exact ConcreteCategory.bijective_of_isIso f.appTop

open CategoryTheory.Limits

/-- The scalar comparison on global sections is the structure map on global
sections with its source identified by the affine adjunction. -/
private theorem scalarComparison {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of R)) :
    Function.Bijective (g.sectionsRingMap ⊤).hom ↔ IsIso g.appTop := by
  unfold Scheme.Hom.sectionsRingMap
  rw [Scheme.Hom.appLE_top_eq_appTop]
  exact (ConcreteCategory.isIso_iff_bijective _).symm.trans (isIso_comp_left_iff _ _)

theorem Scheme.bijective_algebraMap_sections_of_isProper_of_isIntegral
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k))
    [IsProper π] [IsIntegral X] :
    let := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
    Function.Bijective (algebraMap k Γ(X, ⊤)) := by
  change Function.Bijective (π.sectionsRingMap ⊤).hom
  unfold Scheme.Hom.sectionsRingMap
  rw [Scheme.Hom.appLE_top_eq_appTop]
  exact bijective_algebraMap_appTop_of_isProper_of_isIntegral k π

theorem Scheme.bijective_algebraMap_sections_baseChange_of_bijective_of_field
    (k : Type u) [Field k] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated π] [QuasiCompact π]
    (hX : let := Scheme.TwoAffineOpenCover.algebraOfHom π ⊤
      Function.Bijective (algebraMap k Γ(X, ⊤)))
    (A : Type u) [CommRing A] [Algebra k A] :
    let := Scheme.TwoAffineOpenCover.algebraOfHom
      (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap k A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback π (Scheme.TwoAffineOpenCover.specMap k A),
      ⊤)) := by
  let g := Scheme.TwoAffineOpenCover.specMap k A
  have : IsIso π.appTop := (scalarComparison π).mp hX
  apply (scalarComparison (pullback.snd π g)).mpr
  exact (isPushout_pullback_appTop_of_flat π g).isIso_inr_of_isIso

theorem bijective_appTop_pullback_snd_residue_of_bijective_appTop_of_isReduced
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (hΓ : Function.Bijective f.appTop)
    [IsReduced (pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))] :
    Function.Bijective
      (pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).appTop := by
  let k := IsLocalRing.ResidueField R
  let a := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p := pullback.snd f a
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hΓ
  have : GeometricallyConnected f :=
    Stacks.SteinFactorization.geometricallyConnected_of_isIso_appTop f
  have : IsDomain Γ(pullback f a, ⊤) :=
    (Stacks.AlgebraicGeometry.ProperSectionsGeom.isField_globalSections_of_geometricallyConnected
      k p).isDomain
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (IsAlgClosed.ringHom_bijective_of_isIntegral _
        (Stacks.AlgebraicGeometry.ProperGeomConnected.isIntegral_toSpecΓ_algebraMap p))
  have : IsIso p.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv _
  exact ConcreteCategory.bijective_of_isIso p.appTop

theorem bijective_appTop_pullback_snd_of_bijective_appTop_fiberToSpecResidueField
    {X Y : Scheme.{u}} (q : X ⟶ Y) [QuasiCompact q] [QuasiSeparated q]
    {K : Type u} [Field K] (k : Spec (CommRingCat.of K) ⟶ Y)
    (h : Function.Bijective (q.fiberToSpecResidueField (k.base (IsLocalRing.closedPoint
      K))).appTop) :
    Function.Bijective (pullback.snd q k).appTop := by
  let y := k (IsLocalRing.closedPoint K)
  let i := Y.fromSpecResidueField y
  let a := Spec.map (Y.descResidueField (Scheme.stalkClosedPointTo k))
  have eq : a ≫ i = k := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y k
  let b : pullback q k ⟶ pullback q i :=
    pullback.lift (pullback.fst q k) (pullback.snd q k ≫ a)
      (by rw [Category.assoc, eq, pullback.condition])
  have square : IsPullback b (pullback.snd q k) (pullback.snd q i) a := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q i)
    unfold b
    rw [pullback.lift_fst, eq]
    exact IsPullback.of_hasPullback q k
  have : CompactSpace ↥(Limits.pullback q i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd q i)
  have : QuasiSeparatedSpace ↥(Limits.pullback q i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd q i)
  have : IsIso (pullback.snd q i).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have : IsIso (pullback.snd q k).appTop := (isPushout_appTop_of_flat square).isIso_inr_of_isIso
  exact ConcreteCategory.bijective_of_isIso _

/-- Universal scalar sections over affine tests suffice for every base change.
Compute the restriction on an affine open by pasting its pullback square with
the chart isomorphism and the base change square. -/
theorem bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R
        A), ⊤)))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Function.Bijective (pullback.snd c t).appTop := by
  let p := pullback.snd c t
  refine bijective_app_of_forall_isAffineOpen p ?_ ⊤
  intro U hU
  apply bijective_app_of_bijective_appTop_morphismRestrict
  let g := (p ∣_ U) ≫ hU.isoSpec.hom
  have chart : IsPullback (𝟙 _) g (p ∣_ U) hU.isoSpec.inv := by
    apply IsPullback.of_horiz_isIso
    constructor
    unfold g
    rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have sq := chart.paste_horiz ((isPullback_morphismRestrict p U).flip.paste_horiz
    (IsPullback.of_hasPullback c t))
  let := Scheme.TwoAffineOpenCover.algebraOfHom t U
  let a := Scheme.TwoAffineOpenCover.specMap R Γ(T, U)
  have ea : hU.isoSpec.inv ≫ U.ι ≫ t = a := by
    rw [← Category.assoc, hU.isoSpec_inv_ι]
    exact (Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp t hU).symm
  rw [ea] at sq
  have : IsIso (pullback.snd c a).appTop := (scalarComparison _).mp (hH0 Γ(T, U))
  have : IsIso sq.isoPullback.hom.appTop := Scheme.Γ.map_isIso sq.isoPullback.hom.op
  have hg : IsIso g.appTop := by
    rw [← sq.isoPullback_hom_snd, Scheme.Hom.comp_appTop]
    infer_instance
  have : IsIso hU.isoSpec.hom.appTop := Scheme.Γ.map_isIso hU.isoSpec.hom.op
  unfold g at hg
  rw [Scheme.Hom.comp_appTop] at hg
  exact (ConcreteCategory.isIso_iff_bijective _).mp ((isIso_comp_left_iff _ _).mp hg)

end AlgebraicGeometry
