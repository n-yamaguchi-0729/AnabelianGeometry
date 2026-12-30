/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Sites.Small
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.DescentClasses
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleGluingOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullbackOpenCover
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.RigidifiedBundleFibrewiseAlgebraicEquivalencePullbackOpenCover

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
/-! # Zariski descent of fibrewise algebraically trivial bundles -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

namespace AlgebraicGeometry.RelPicard

theorem isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_bijective_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
          (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤))) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  classical
  let B := Spec (CommRingCat.of R)
  let P := algEquivZeroCut c ε
  let F := relSubPicPresheaf c ε P
  have topology : Scheme.zariskiTopology.over B =
      (Scheme.overPretopology @IsOpenImmersion B).toGrothendieck :=
    Scheme.overGrothendieckTopology_eq_toGrothendieck_overPretopology _ _
  rw [topology, Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{u}]
  intro Y E
  let cover : Scheme.Cover.{u} (Scheme.precoverage @IsOpenImmersion) Y.left :=
    E.map (Over.forget B) le_rfl
  let t := fun i => (E.X i).hom
  let p : ∀ i, SchemeHomOver (t i) Y.hom := fun i => ⟨(E.f i).left, Over.w (E.f i)⟩
  have openMaps : ∀ i, IsOpenImmersion (p i).val := fun i => cover.map_prop i
  have covers : ∀ a : Y.left, ∃ i, a ∈ Set.range (p i).val.base := by
    intro a
    obtain ⟨i, b, hb⟩ := cover.exists_eq a
    exact ⟨i, b, hb⟩
  have separated : ∀ a b : F.obj (op Y), (∀ i, F.map (E.f i).op a = F.map (E.f i).op b) →
      a = b := by
    intro a b eq
    obtain ⟨A, -, ha⟩ := P.section_rep (X := Y) a
    obtain ⟨D, -, hb⟩ := P.section_rep (X := Y) b
    apply Subtype.ext
    rw [← ha, ← hb]
    apply Quotient.sound
    apply RigidifiedLineBundle.nonempty_iso_of_pullbackAlong_openCover_of_bijective_sections
      R c ε hH0 Y.hom t p covers A D
    exact fun i => (P.restrictions_eq_iff (E.f i) (E.f i) (x := a) (y := b) ha hb).mp (eq i)
  change Presieve.IsSheafFor F (Presieve.ofArrows E.X E.f)
  rw [Presieve.isSheafFor_arrows_iff]
  intro x agree
  choose M mem rep using fun i => P.section_rep (X := E.X i) (x i)
  have overlap : ∀ i j (Z : Scheme.{u}) (z : Z ⟶ B)
      (a : SchemeHomOver z (t i)) (b : SchemeHomOver z (t j)),
      a.val ≫ (p i).val = b.val ≫ (p j).val →
      Nonempty (((M i).pullbackAlong a).L ≅ ((M j).pullbackAlong b).L) := by
    intro i j Z z a b eq
    let u : Over.mk z ⟶ E.X i := Over.homMk a.val a.property
    let v : Over.mk z ⟶ E.X j := Over.homMk b.val b.property
    apply (P.restrictions_eq_iff u v (x := x i) (y := x j) (rep i) (rep j)).mp
    exact agree i j (Over.mk z) u v (by ext; exact eq)
  obtain ⟨N, iso⟩ := RigidifiedLineBundle.exists_gluing_openCover_of_bijective_sections
    R c ε hH0 Y.hom t p covers M overlap
  have trivial : FibrewiseAlgEquivZero N := by
    apply RigidifiedLineBundle.fibrewiseAlgEquivZero_of_pullbackAlong_openCover R c ε Y.hom t p
      covers
    exact fun i => FibrewiseAlgEquivZero.congr (M := M i) ((iso i).map Iso.symm) (mem i)
  let y : F.obj (op Y) := ⟨Quotient.mk _ N, trivial⟩
  have hy : ∀ i, F.map (E.f i).op y = x i := by
    intro i
    apply Subtype.ext
    rw [← rep i]
    exact Quotient.sound (iso i)
  exact ⟨y, hy, fun z hz => separated z y fun i => (hz i).trans (hy i).symm⟩

end AlgebraicGeometry.RelPicard
