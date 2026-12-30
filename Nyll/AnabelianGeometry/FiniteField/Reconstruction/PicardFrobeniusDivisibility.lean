/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicPointsEquivariance
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.AbelJacobiPicardRepresentability
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Existence
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CyclotomicDivisiblePoints

/-!
# Frobenius and cyclotomic divisible subgroups of Pic⁰

We use the same semilinear automorphism for the action on the geometric
places and the comparison with the points of the representing Jacobian.
The comparison only needs a base point over the finite field of definition.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian

namespace AnabelianGeometry.FiniteField

/-- On a geometric curve model, the action on places induced by coefficient
Frobenius admits no cyclotomic divisible prime-to-characteristic subgroup of Pic⁰. -/
theorem exists_pic0Frobenius_with_divisible_vanishing
    (k : Type) [Field k] [Fintype k]
    {K F : Type} [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    {C : Scheme} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase) :
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
    ∃ g : SemilinearAut K F,
      (∀ a, SemilinearAut.baseAut g a = a ^ Fintype.card k) ∧
      (∀ x y : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase,
        y.val ≫ eC.hom ≫ pullback.fst c (specMap k K) =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val ≫
            eC.hom ≫ pullback.fst c (specMap k K) →
        M.pointEquivPlace y = g • M.pointEquivPlace x) ∧
      ∀ {A : Type} [AddCommGroup A] (f : A →+ Pic0 K F),
        (∀ a : A, ∃ n : ℕ+, IsUnit ((n : ℕ) : k) ∧ (n : ℕ) • a = 0) →
        (∀ n : ℕ+, Function.Surjective fun a : A => (n : ℕ) • a) →
        (∀ a, g • f a = Fintype.card k • f a) → f = 0 := by
  intro σ
  obtain ⟨D, ⟨hD⟩, hsD, hpD, hgD⟩ := exists_representsRelSubPic_of_field k c ε
  have : Smooth D.toBase := hsD
  have : IsProper D.toBase := hpD
  have : GeometricallyConnected D.toBase := hgD
  have : CompactSpace D.P := QuasiCompact.compactSpace_of_compactSpace D.toBase
  obtain ⟨aj, _, hclass⟩ := exists_abelJacobi_of_representsRelSubPic k c ε D hD
  obtain ⟨e, _, he⟩ := JacobianVarieties.Picard.exists_pic0_algPoints_equivariant_of_abelJacobi
    c ε D hD aj hclass M eC heC
  obtain ⟨θ, g, hproj, hbase, hg, _, hpt, hge⟩ := he σ
  refine ⟨g, fun a => ?_, ?_, ?_⟩
  · rw [hg]
    rfl
  · intro x y hy
    apply hpt
    apply (cancel_mono eC.hom).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, hproj]
      exact hy
    · simp only [Category.assoc, heC, hbase, ← Category.assoc y.val M.toBase,
        x.property, y.property, Category.id_comp, Category.comp_id]
  · intro A _ f htor hdiv hF
    have hz := representedJacobian_eq_zero_of_divisible_frobenius_pow_scalar
      k K c ε D hD 1 one_ne_zero htor hdiv (e.toAddMonoidHom.comp f) (by
        intro a
        rw [pow_one, pow_one]
        change σ • e (f a) = Fintype.card k • e (f a)
        rw [← hge, hF, map_nsmul])
    apply AddMonoidHom.ext
    intro a
    apply e.injective
    change e (f a) = e 0
    rw [map_zero]
    exact DFunLike.congr_fun hz a

end AnabelianGeometry.FiniteField
