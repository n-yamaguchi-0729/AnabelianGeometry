/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicBoundaryLabels
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootScaling

/-! # The actual cyclic root automorphisms in the retained rational coordinate

The automorphism is the original Kummer root scaling transported through the
proved quotient-root coordinate. Its coefficient embedding is fixed, and its
literal finite-place action is multiplication by the same root of unity.
No deck transformation or boundary-coordinate action is assumed.
-/

@[expose] public section
noncomputable section

open AlgebraicCurve JacobianVarieties.Kummer
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

variable {k : Type} [Field k] (m : ℕ)

/-- Transport the original root-scaling automorphism through the unchanged
Kummer quotient coordinate. -/
def rationalCyclicDeckCoordinate
    (e : AdjoinRoot (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) ≃ₐ[k]
      RatFunc k) (ζ : rootsOfUnity m k) : RatFunc k ≃ₐ[k] RatFunc k :=
  (e.symm.trans ((kummerRootScaleEquiv m (RatFunc.X : RatFunc k)
    (restrictRootsOfUnity (algebraMap k (RatFunc k)) m ζ)).restrictScalars k)).trans e

/-- The original deck automorphism scales the actual root coordinate. -/
theorem rationalCyclicDeckCoordinate_X
    (hm : 0 < m)
    (e : AdjoinRoot (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) ≃ₐ[k]
      RatFunc k)
    (hroot : e (AdjoinRoot.root _) = RatFunc.X)
    (hcoeff : ∀ f : RatFunc k, e (AdjoinRoot.of _ f) = ratFuncPowerHom k m hm f)
    (ζ : rootsOfUnity m k) :
    rationalCyclicDeckCoordinate m e ζ RatFunc.X =
      algebraMap k (RatFunc k) (ζ.val : k) * RatFunc.X := by
  let A := AdjoinRoot (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k))
  let z := restrictRootsOfUnity (algebraMap k (RatFunc k)) m ζ
  have hpre : e.symm RatFunc.X = AdjoinRoot.root _ := by
    apply e.injective
    exact (e.apply_symm_apply RatFunc.X).trans hroot.symm
  change e (kummerRootScale m (RatFunc.X : RatFunc k) z (e.symm RatFunc.X)) = _
  rw [hpre, kummerRootScale_root, map_mul, hroot]
  have hconst : e (algebraMap (RatFunc k) A (z.val : RatFunc k)) =
      algebraMap k (RatFunc k) (ζ.val : k) :=
    (hcoeff (algebraMap k (RatFunc k) (ζ.val : k))).trans
      ((ratFuncPowerHom k m hm).commutes (ζ.val : k))
  exact congrArg (fun a : RatFunc k => a * RatFunc.X) hconst

/-- The deck automorphism fixes the original base coordinate and every base
rational function through the actual power embedding. -/
theorem rationalCyclicDeckCoordinate_coeff
    (hm : 0 < m)
    (e : AdjoinRoot (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) ≃ₐ[k]
      RatFunc k)
    (hcoeff : ∀ f : RatFunc k, e (AdjoinRoot.of _ f) = ratFuncPowerHom k m hm f)
    (ζ : rootsOfUnity m k) (f : RatFunc k) :
    rationalCyclicDeckCoordinate m e ζ (ratFuncPowerHom k m hm f) =
      ratFuncPowerHom k m hm f := by
  have hpre : e.symm (ratFuncPowerHom k m hm f) = AdjoinRoot.of _ f := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (hcoeff f).symm
  change e (kummerRootScale m (RatFunc.X : RatFunc k)
    (restrictRootsOfUnity (algebraMap k (RatFunc k)) m ζ)
      (e.symm (ratFuncPowerHom k m hm f))) = _
  rw [hpre]
  exact (congrArg e ((kummerRootScale m (RatFunc.X : RatFunc k)
    (restrictRootsOfUnity (algebraMap k (RatFunc k)) m ζ)).commutes f)).trans (hcoeff f)

/-- Restriction along the actual deck automorphism sends a finite label a to ζa. -/
theorem rationalCyclicDeckCoordinate_place
    (hm : 0 < m)
    (e : AdjoinRoot (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) ≃ₐ[k]
      RatFunc k)
    (hroot : e (AdjoinRoot.root _) = RatFunc.X)
    (hcoeff : ∀ f : RatFunc k, e (AdjoinRoot.of _ f) = ratFuncPowerHom k m hm f)
    (ζ : rootsOfUnity m k) (a : k) :
    let d := rationalCyclicDeckCoordinate m e ζ
    (RationalFunctionField.placeOfPoint k a).restrictAlong d.toAlgHom
      d.toRingEquiv.finite.to_isIntegral =
        RationalFunctionField.placeOfPoint k ((ζ.val : k) * a) := by
  intro d
  apply ratFunc_place_eq_of_hasValue_coordinate (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)
    RatFunc.X rfl _ _ ((ζ.val : k) * a) _ (ratFunc_placeOfPoint_hasValue_X _)
  apply (Place.hasValue_restrictAlong_iff d.toAlgHom d.toRingEquiv.finite.to_isIntegral
    (RationalFunctionField.placeOfPoint k a) RatFunc.X ((ζ.val : k) * a)).mpr
  have hX : d RatFunc.X = algebraMap k (RatFunc k) (ζ.val : k) * RatFunc.X :=
    rationalCyclicDeckCoordinate_X m hm e hroot hcoeff ζ
  change (RationalFunctionField.placeOfPoint k a).HasValue (d RatFunc.X) ((ζ.val : k) * a)
  rw [hX]
  exact ((RationalFunctionField.placeOfPoint k a).hasValue_algebraMap (ζ.val : k)).mul
    (ratFunc_placeOfPoint_hasValue_X a)

/-- Construct the unchanged cyclic quotient coordinate and all of its actual
deck actions, including their precise action on original finite boundary labels. -/
theorem exists_rationalCyclicDeckCoordinates (hm : 0 < m) :
    ∃ e : AdjoinRoot (Polynomial.X ^ m - Polynomial.C (RatFunc.X : RatFunc k)) ≃ₐ[k]
        RatFunc k,
      e (AdjoinRoot.root _) = RatFunc.X ∧
      (∀ f : RatFunc k, e (AdjoinRoot.of _ f) = ratFuncPowerHom k m hm f) ∧
      ∀ ζ : rootsOfUnity m k,
        rationalCyclicDeckCoordinate m e ζ RatFunc.X =
          algebraMap k (RatFunc k) (ζ.val : k) * RatFunc.X ∧
        (∀ f : RatFunc k, rationalCyclicDeckCoordinate m e ζ (ratFuncPowerHom k m hm f) =
          ratFuncPowerHom k m hm f) ∧
        ∀ a : k, let d := rationalCyclicDeckCoordinate m e ζ
          (RationalFunctionField.placeOfPoint k a).restrictAlong d.toAlgHom
            d.toRingEquiv.finite.to_isIntegral =
              RationalFunctionField.placeOfPoint k ((ζ.val : k) * a) := by
  obtain ⟨e, hroot, hcoeff⟩ := rationalCyclic_exists_rootCoordinate k m hm
  exact ⟨e, hroot, hcoeff, fun ζ =>
    ⟨rationalCyclicDeckCoordinate_X m hm e hroot hcoeff ζ,
      rationalCyclicDeckCoordinate_coeff m hm e hcoeff ζ,
      rationalCyclicDeckCoordinate_place m hm e hroot hcoeff ζ⟩⟩

end AnabelianGeometry.KummerTheory
