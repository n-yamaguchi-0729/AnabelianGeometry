/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Albanese.SeparableAlbaneseChartGlue
public import Nyll.JacobianVarieties.Albanese.GeometricPaddedDivisors
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.AbelJacobiPicardRepresentability
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Nyll.AlgebraicCurves.Geometry.Schemes.Points.SchemeHomOverExtAlgebraicClosurePoint
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Actual Abel--Jacobi factorization after a finite separable extension

Over the field extension constructed from the curve's chart sections, the glued
divisor sum factors every pointed morphism to a smooth proper geometrically
integral group scheme. The equality is checked on geometric points using actual
padded divisors, then geometric density gives equality of scheme morphisms.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian
open AlgebraicCurves.Geometry.Schemes.Proofs
open SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat

namespace JacobianVarieties.Albanese

open RigKerGeomPoints renaming ext_of_forall_geometric_point → geometricHomExt in
/-- A finite separable extension constructed from the pointed curve admits the
actual Abel--Jacobi factorization for every smooth proper geometrically integral
group target. The same morphism retains its full geometric point-class formula. -/
theorem exists_finite_separable_abelJacobi_factorization
    (K : Type u) [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (_ : Algebra.IsSeparable K L),
      let cL := SmoothProperCurve.baseChange K c L
      let εL := sectionBaseChange L ε
      ∀ (P : RelativePic0Designation L cL)
        [LocallyOfFiniteType P.toBase] [IsReduced P.P]
        (h : RepresentsRelSubPic cL εL (algEquivZeroCut cL εL) P),
        ∃ aj : SchemeHomOver cL P.toBase,
          εL.val ≫ aj.val = P.zeroSection ∧
          (∀ (F : Type u) [Field F]
            (s : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of L))
            (x : SchemeHomOver s cL),
            Nonempty ((h.poincare.pullbackAlong
              ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans
                ((congrArg (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
              (RelEffCartierDiv.ofPoint cL x.val x.property).lineBundle ⊗
                (RelEffCartierDiv.ofPoint cL (s ≫ εL.val)
                  ((Category.assoc _ _ _).trans
                    ((congrArg (s ≫ ·) εL.property).trans (Category.comp_id s)))).idealModule)) ∧
          ∀ (B : Scheme.{u}) (b : B ⟶ Spec (CommRingCat.of L)) [Smooth b] [IsProper b]
            [GeometricallyIntegral b] (G : RelativeGroupLaw L b) (q : SchemeHomOver cL b),
            NeronModelInfra.schemeHomOverComp εL q = G.one (𝟙 _) →
              ∃ ψ : SchemeHomOver P.toBase b, aj.val ≫ ψ.val = q.val := by
  obtain ⟨L, hL, hKL, hfin, hsep, hglue⟩ := exists_finite_separable_divisorSum_glue K c ε
  refine ⟨L, hL, hKL, hfin, hsep, ?_⟩
  intro cL εL P _ _ h
  obtain ⟨aj, haj, hclass⟩ := exists_abelJacobi_of_representsRelSubPic L cL εL P h
  refine ⟨aj, haj, hclass, ?_⟩
  intro B b _ _ _ G q hq
  obtain ⟨r, hr, Y, y, U, hU, σ, hσ, sum, ψ, hI, hsum, hfield, _⟩ :=
    hglue P h B b G q
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have : IsReduced (pullback c (specMap K L)) := isReduced_of_smooth_of_isAffine cL
  refine ⟨ψ, ?_⟩
  let s : Spec (CommRingCat.of (AlgebraicClosure L)) ⟶ Spec (CommRingCat.of L) :=
    specMap L (AlgebraicClosure L)
  apply geometricHomExt (R := L) (L := AlgebraicClosure L)
    (algebraMap L (AlgebraicClosure L)).injective cL b (aj.val ≫ ψ.val) q.val
    (by rw [Category.assoc, ψ.property, aj.property]) q.property
  intro x hx
  let z : SchemeHomOver s cL := ⟨x, hx⟩
  obtain ⟨D, hD, ⟨eD⟩⟩ :=
    exists_padded_divisor_twist_iso_of_fieldMap cL εL (AlgebraicClosure L) s z n
  obtain ⟨eaj⟩ := hclass (AlgebraicClosure L) s z
  have hp := hfield (AlgebraicClosure L) s D
    ⟨x ≫ aj.val, by rw [Category.assoc, aj.property, hx]⟩ ⟨eD ≪≫ eaj.symm⟩
  rw [Category.assoc] at hp
  exact hp.trans (padded_divisor_sum_of_fieldMap cL εL (AlgebraicClosure L) s z n
    hU σ hσ hI G q hq sum hsum D hD)

end JacobianVarieties.Albanese
