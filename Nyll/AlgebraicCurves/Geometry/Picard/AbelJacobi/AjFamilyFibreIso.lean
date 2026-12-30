/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackOfPoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso

/-! # Fibres of the Abel–Jacobi family -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules.TwistComparison
  NeronModelInfra

theorem _root_.AlgebraicGeometry.RelPicard.nonempty_ajFamily_pullbackAlong_iso
    {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of k)}
    [IsSeparated a] [SmoothOfRelativeDimension 1 a]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a)
    {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of k)) (t : SchemeHomOver s a) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd a t)).obj (ajFamily (a := a) ε) ≅
      (RelEffCartierDiv.ofPoint a t.val t.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint a (s ≫ ε.val)
          ((Category.assoc _ _ _).trans
            ((congrArg (s ≫ ·) ε.property).trans (Category.comp_id s)))).idealModule) := by
  have graph (p : A ⟶ A) (hp : p ≫ a = a) (q : T ⟶ A) (hq : q ≫ a = s)
      (eq : t.val ≫ p = q) :
      Correspond (baseChangeSnd a t) (RelEffCartierDiv.ofPoint a p hp).lineBundle
        (RelEffCartierDiv.ofPoint a q hq).lineBundle ∧
      Correspond (baseChangeSnd a t) (RelEffCartierDiv.ofPoint a p hp).idealModule
        (RelEffCartierDiv.ofPoint a q hq).idealModule := by
    subst q
    exact both (baseChangeSnd a t) (RelEffCartierDiv.ofPoint a p hp).isInvertible_I
      (RelEffCartierDiv.ofPoint a _ hq).isInvertible_I
      (congrArg RelEffCartierDiv.I (RelEffCartierDiv.pullbackAlong_ofPoint a p hp t.val t.property))
  have over : (s ≫ ε.val) ≫ a = s := by rw [Category.assoc, ε.property, Category.comp_id]
  exact pair (baseChangeSnd a t)
    (graph (𝟙 A) (Category.id_comp a) t.val t.property (Category.comp_id _)).1
    (graph (a ≫ ε.val) (comp_point_comp ε) (s ≫ ε.val) over
      (by rw [← Category.assoc, t.property])).2

theorem _root_.AlgebraicGeometry.RelPicard.nonempty_ajFamily_fibre_iso
    {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of k)}
    [IsSeparated a] [SmoothOfRelativeDimension 1 a]
    (ε t : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd a t)).obj (ajFamily (a := a) ε) ≅
      pointSubBasepointModule (a := a) t ε) := by
  have result := nonempty_ajFamily_pullbackAlong_iso ε (𝟙 _) t
  rw [RelEffCartierDiv.ofPoint_congr a (Category.id_comp ε.val) _ ε.property] at result
  exact result
