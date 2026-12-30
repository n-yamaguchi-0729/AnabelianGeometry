/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.OpenChart.Affine
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.MarkedCurveOpenChart
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Topology.JacobsonSpace

/-!
# A finite étale chart on a smooth connected curve

A rational point gives an affine étale coordinate. Restricting over a
principal open in the affine line makes the coordinate finite étale,
and the restricted source stays integral. Over an algebraically closed
field a closed point supplies the required rational point.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open CategoryTheory AlgebraicGeometry Polynomial

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
  [ConnectedSpace X] [SmoothOfRelativeDimension 1 f]

/-- Given a rational point, a smooth connected curve has a nonempty
integral open admitting a finite étale coordinate over a principal open
of the affine line. The coordinate is a morphism over the base field. -/
theorem exists_finiteEtale_openChart_of_section (ε : Spec (.of K) ⟶ X)
    (hε : ε ≫ f = 𝟙 _) :
    ∃ (r : K[X]) (_ : r ≠ 0) (U : Scheme.{u}) (_ : IsIntegral U)
      (j : U ⟶ X) (_ : IsOpenImmersion j) (q : U ⟶ Spec (.of (Localization.Away r))),
      IsFiniteEtale q ∧ j ≫ f = q ≫
        Spec.map (CommRingCat.ofHom ((algebraMap K[X] (Localization.Away r)).comp C)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace f
  obtain ⟨A, g, σ, v, hv, hg, hvf, _, _⟩ :=
    EtaleFundamentalGroups.Kummer.exists_etale_affineOpen_section_coordinate (.of K) f ε hε
  have : Nonempty (Spec A) := ⟨Spec.map σ (IsLocalRing.closedPoint K)⟩
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion v)
  let : Algebra K[X] A := g.toAlgebra
  have : Algebra.Etale K[X] A := hg.toAlgebra
  obtain ⟨r, hr, U, hU, j, hj, q, hq, hs⟩ :=
    exists_finiteEtale_affine_restriction K[X] A
  refine ⟨r, hr, U, hU, j ≫ v, inferInstance, q, hq, ?_⟩
  have he : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K[X] A)) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* K[X])) := by
    rw [hvf, ← Spec.map_comp]
    rfl
  rw [Category.assoc, he, ← Category.assoc, ← hs.w, Category.assoc, ← Spec.map_comp]
  rfl

include f in
/-- Every smooth connected curve over an algebraically closed field has
a connected open admitting a finite étale map to a principal open of the
affine line. The characteristic of the field is arbitrary. -/
theorem exists_finiteEtale_openChart [IsAlgClosed K] :
    ∃ (r : K[X]) (_ : r ≠ 0) (U : Scheme.{u}) (_ : ConnectedSpace U)
      (j : U ⟶ X) (_ : IsOpenImmersion j) (q : U ⟶ Spec (.of (Localization.Away r))),
      IsFiniteEtale q := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (X := X) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  obtain ⟨ε, hε⟩ := (pointEquivClosedPoint f).symm ⟨x, hx⟩
  obtain ⟨r, hr, U, hU, j, hj, q, hq, _⟩ := exists_finiteEtale_openChart_of_section f ε hε
  exact ⟨r, hr, U, inferInstance, j, hj, q, hq⟩

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
