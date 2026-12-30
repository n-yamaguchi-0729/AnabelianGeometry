/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.AlgebraicallyClosedTwistCohomology
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreFinrankH0EqSubsingletonH1Iff
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId

/-! # Cohomology of twists at arbitrary field points -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open AlgebraicCurve MonoidalCategory

section Marked

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]
  (ε : SchemeHomOver (𝟙 (Spec (.of R))) c) (t : T ⟶ Spec (.of R))

theorem invertible_marked_ideal : (sectionIdeal c ε t).IsInvertible := by
  have : SmoothOfRelativeDimension 1 (pullback.snd c t) :=
    SmoothOfRelativeDimension.pullback_snd 1 c t
  exact Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := pullback.snd c t)
    (rigSection c t ε) (pullback.lift_snd _ _ _)

theorem invertible_marked_twist (n : ℕ) : Scheme.Modules.IsInvertible (sectionTwist c ε t n) :=
  ((invertible_marked_ideal ε t).pow n).isInvertible_invModule

end Marked

theorem subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
        (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
          r))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
            r))).H0 =
          r + 1 - g := by
  intro k _ s W
  let K := AlgebraicClosure k
  have inv := M.isInvertible.tensor (invertible_marked_twist ε t r)
  obtain ⟨V, rank, vanishing⟩ :=
    exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff c t _ inv s W K
  obtain ⟨zero, dim⟩ :=
    subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero_of_isAlgClosed
      R c ε g hg M hM r hr K (Scheme.TwoAffineOpenCover.specMap k K ≫ s) V
  exact ⟨vanishing.mp zero, rank.symm.trans dim⟩

end AlgebraicGeometry.RelPicard

end
