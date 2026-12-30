/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.IsoTensorUnitFibrewiseAlgebraicEquivalence
public import Nyll.SchemeTheory.Morphisms.GeometricPointComparison

/-! # Finiteness of the genus-zero Picard scheme -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian AlgebraicCurve

theorem RepresentsRelSubPic.universallyInjective_of_trivial
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {P : SubPicCondition c ε}
    {J : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε P J)
    (trivial : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of R))
      (M : RigidifiedLineBundle c ε t), P.P t M →
      Nonempty (M.L ≅ (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L)) :
    UniversallyInjective J.toBase := by
  apply UniversallyInjective.of_forall_isAlgClosed_points_eq
  intro K _ _ x y eq
  let t := x ≫ J.toBase
  let E := h.pointsEquiv t
  have collapse (z : (relSubPicPresheaf c ε P).obj (op (Over.mk t))) :
      z.val = relPicardPresheaf.unitClass c ε (Over.mk t) := by
    obtain ⟨a, ha⟩ := z
    induction a using Quotient.ind with
    | _ M => exact Quotient.sound (trivial K t M ha)
  have same : (⟨x, rfl⟩ : SchemeHomOver t J.toBase) = ⟨y, eq.symm⟩ :=
    E.injective (Subtype.ext ((collapse _).trans (collapse _).symm))
  exact congrArg Subtype.val same

theorem isFinite_toBase_of_geometricFibre_genus_eq_zero
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (J : RelativePic0Designation k c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    (hpr : IsProper J.toBase)
    (hg : ∀ (k' : Type u) [Field k'] [IsAlgClosed k'] (s : Spec (CommRingCat.of k') ⟶ Spec
      (CommRingCat.of k))
      (L : Type u) [Field L] [Algebra k' L] (M : CurveModel k' L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k' L) (g' : ℕ),
      (∀ D : Divisor k' L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = 0) :
    IsFinite J.toBase := by
  have : IsProper J.toBase := hpr
  have : UniversallyInjective J.toBase := h.universallyInjective_of_trivial
    (nonempty_iso_tensorUnit_of_fibrewiseAlgEquivZero_of_genus_eq_zero k c ε hg)
  exact IsFinite.of_isProper_of_locallyQuasiFinite J.toBase

end AlgebraicGeometry.RelPicard

end
