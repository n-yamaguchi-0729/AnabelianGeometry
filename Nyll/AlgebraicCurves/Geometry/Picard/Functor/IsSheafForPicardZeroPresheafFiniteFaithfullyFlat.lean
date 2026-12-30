/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.DescentClasses
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleDescentFiniteFaithfullyFlat
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedBundleIsoPullbackFiniteFaithfullyFlat
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.RigidifiedAlgebraicEquivalenceDescent

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
/-! # Descent of algebraically trivial classes along a finite faithfully flat extension -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve RigidifiedLineBundle

theorem isSheafFor_relSubPicPresheaf_algEquivZeroCut_finite_faithfullyFlat_of_bijective_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
          (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Module.FaithfullyFlat R R']
    (T : Over (Spec (CommRingCat.of R))) :
    Presieve.IsSheafFor (relSubPicPresheaf c ε (algEquivZeroCut c ε))
      (Presieve.singleton
        ((Over.mapPullbackAdj (SmoothProperCurve.specMap R R')).counit.app T)) := by
  let S := specMap R R'
  let D := (Over.map S).obj ((Over.pullback S).obj T)
  let q : D ⟶ T := (Over.mapPullbackAdj S).counit.app T
  let P := algEquivZeroCut c ε
  let F := relSubPicPresheaf c ε P
  have projection : q.left = pullback.fst T.hom S := by
    simp only [q, Over.mapPullbackAdj_counit_app, Over.homMk_left]
  have projEq : (⟨q.left, Over.w q⟩ : SchemeHomOver D.hom T.hom) =
      ⟨pullback.fst T.hom S, pullback.condition⟩ := Subtype.ext projection
  have unique : Function.Injective (F.map q.op) := by
    intro x y eq
    obtain ⟨M, -, hm⟩ := P.section_rep (X := T) x
    obtain ⟨N, -, hn⟩ := P.section_rep (X := T) y
    have iso := (P.restrictions_eq_iff q q (x := x) (y := y) hm hn).mp eq
    rw [projEq] at iso
    apply Subtype.ext
    rw [← hm, ← hn]
    exact Quotient.sound (nonempty_iso_of_pullback_finite_faithfullyFlat_of_bijective_sections
      R c ε hH0 R' T.hom M N iso)
  change Presieve.IsSheafFor F (Presieve.singleton q)
  rw [Presieve.isSheafFor_singleton]
  intro x agree
  obtain ⟨M, mem, rep⟩ := P.section_rep (X := D) x
  have matching : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (.of R)) (a b : SchemeHomOver z D.hom),
      a.val ≫ pullback.fst T.hom S = b.val ≫ pullback.fst T.hom S →
        Nonempty ((M.pullbackAlong a).L ≅ (M.pullbackAlong b).L) := by
    intro Z z a b eq
    let u : Over.mk z ⟶ D := Over.homMk a.val a.property
    let v : Over.mk z ⟶ D := Over.homMk b.val b.property
    apply (P.restrictions_eq_iff u v (x := x) (y := x) rep rep).mp
    apply agree u v
    ext
    change a.val ≫ q.left = b.val ≫ q.left
    rw [projection, eq]
  obtain ⟨N, iso⟩ :=
    exists_descent_finite_faithfullyFlat_of_bijective_sections R c ε hH0 R' T.hom M matching
  have hn : FibrewiseAlgEquivZero N :=
    fibrewiseAlgEquivZero_of_pullback_finite_faithfullyFlat R c ε R' T.hom N
      (FibrewiseAlgEquivZero.congr (M := M) (iso.map Iso.symm) mem)
  let y : F.obj (op T) := ⟨Quotient.mk _ N, hn⟩
  have hy : F.map q.op y = x := by
    apply Subtype.ext
    change RigidifiedLineBundle.classesMap (⟨q.left, Over.w q⟩ : SchemeHomOver D.hom T.hom)
      (Quotient.mk _ N) = x.val
    rw [projEq, ← rep]
    exact Quotient.sound iso
  exact ⟨y, hy, fun _ h => unique (h.trans hy.symm)⟩

end AlgebraicGeometry.RelPicard
