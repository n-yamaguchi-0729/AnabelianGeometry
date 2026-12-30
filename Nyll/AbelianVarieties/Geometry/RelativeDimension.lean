/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSmoothOfRelativeDimension
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.Morphisms.SmoothnessCriteria
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Action
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj

/-! # Relative dimension of a group scheme -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

theorem smooth_of_geometricallyReduced_of_locallyOfFiniteType
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    [GeometricallyReduced f] [LocallyOfFiniteType f] (G : RelativeGroupLaw K f) :
    Smooth f :=
  let : GrpObj (Over.mk f) := G.grpObjOverMk
  smooth_of_grpObj f

/-- A product presentation of a kernel pair determines the relative dimensions
of the quotient map and its target. -/
theorem dimensions_of_kernel_pair {k : Type u} [Field k] {N G Q R : Scheme.{u}}
    [Nonempty G] {f : G ⟶ Spec (.of k)} {u : N ⟶ Spec (.of k)}
    {a : R ⟶ N} {b c : R ⟶ G} (product : IsPullback a b u f)
    {q : G ⟶ Q} [Flat q] [Surjective q] [QuasiCompact q] (pair : IsPullback b c q q)
    {v : Q ⟶ Spec (.of k)} (over : q ≫ v = f)
    (g h : ℕ) [SmoothOfRelativeDimension g f] [SmoothOfRelativeDimension h u] :
    SmoothOfRelativeDimension h q ∧ SmoothOfRelativeDimension (g - h) v ∧ h ≤ g := by
  have : SmoothOfRelativeDimension h b :=
    (smoothOfRelativeDimension_isStableUnderBaseChange h).of_isPullback product inferInstance
  have descent : SmoothOfRelativeDimension h q :=
    SmoothOfRelativeDimension.of_isPullback_of_flat_of_surjective h pair
  have : SmoothOfRelativeDimension g (q ≫ v) := over.symm ▸ ‹SmoothOfRelativeDimension g f›
  exact ⟨descent, SmoothOfRelativeDimension.of_comp_of_surjective_of_field v q g h⟩

theorem smoothOfRelativeDimension_of_isPullback_action_of_surjective
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    {N : Scheme.{u}} [Nonempty N] (i : N ⟶ G) [IsClosedImmersion i]
    (h : ℕ) [SmoothOfRelativeDimension h (i ≫ f)]
    {Q : Scheme.{u}} (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q) (hq : q ≫ fQ = f)
    [Flat q] [LocallyOfFinitePresentation q] [Surjective q] [QuasiCompact q]
    (hR : IsPullback (CategoryTheory.Limits.pullback.snd (i ≫ f) f) (L.action i) q q) :
    SmoothOfRelativeDimension h q ∧ SmoothOfRelativeDimension (g - h) fQ ∧ h ≤ g :=
  by
    have : Nonempty G := Nonempty.map i.base inferInstance
    exact dimensions_of_kernel_pair (IsPullback.of_hasPullback (i ≫ f) f) hR hq g h

end GoodReductionJacobian.RelativeGroupLaw
