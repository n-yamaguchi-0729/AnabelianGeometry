/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Base change of the affine Weierstrass coordinate ring -/

public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace WeierstrassCurve.Affine

private abbrev xCoord {R : Type*} [CommRing R] (W : Affine R) : W.CoordinateRing :=
  AdjoinRoot.of W.polynomial X

private abbrev yCoord {R : Type*} [CommRing R] (W : Affine R) : W.CoordinateRing :=
  AdjoinRoot.root W.polynomial

private theorem ringHom_ext_coords {R T : Type*} [CommRing R] [CommRing T] (W : Affine R)
    {f g : W.CoordinateRing →+* T}
    (hC : ∀ r, f (algebraMap R W.CoordinateRing r) = g (algebraMap R W.CoordinateRing r))
    (hX : f (xCoord W) = g (xCoord W)) (hY : f (yCoord W) = g (yCoord W)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hY
  apply Polynomial.ringHom_ext _ hX
  exact hC

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (W : Affine k)

private abbrev Wext := W.map (algebraMap k K)

private def coordinateMap : W.CoordinateRing →ₐ[k] (Wext (K := K) W).CoordinateRing where
  __ := CoordinateRing.map W (algebraMap k K)
  commutes' a := by
    change CoordinateRing.map W (algebraMap k K) (CoordinateRing.mk W (C (C a))) = _
    rw [CoordinateRing.map_mk, map_C]
    change CoordinateRing.mk _ (C ((C a).map (algebraMap k K))) = _
    rw [map_C]
    exact (IsScalarTower.algebraMap_apply k K (Wext (K := K) W).CoordinateRing a).symm

private theorem coordinateMap_x : coordinateMap (K := K) W (xCoord W) = xCoord (Wext W) := by
  change CoordinateRing.map W (algebraMap k K) (CoordinateRing.mk W (C X)) = _
  rw [CoordinateRing.map_mk, map_C]
  change CoordinateRing.mk _ (C ((X : k[X]).map (algebraMap k K))) = _
  rw [map_X]
  rfl

private theorem coordinateMap_y : coordinateMap (K := K) W (yCoord W) = yCoord (Wext W) := by
  change CoordinateRing.map W (algebraMap k K) (CoordinateRing.mk W X) = _
  rw [CoordinateRing.map_mk, map_X]
  rfl

/-- Tensoring the affine coordinate ring with the extension field gives the
coordinate ring of the coefficient-wise base-changed Weierstrass equation. -/
def coordinateRingBaseChangeEquiv :
    (K ⊗[k] W.CoordinateRing) ≃ₐ[K] (W.map (algebraMap k K)).CoordinateRing := by
  let R := W.CoordinateRing
  let S := (Wext (K := K) W).CoordinateRing
  let A := K ⊗[k] R
  let i : R →ₐ[k] A := Algebra.TensorProduct.includeRight
  let e := Algebra.TensorProduct.liftEquivRight k K R S
  let F : A →ₐ[K] S := e (coordinateMap (K := K) W)
  have hF (t : R) : F (i t) = coordinateMap (K := K) W t :=
    AlgHom.congr_fun (e.symm_apply_apply _) t
  let x := i (xCoord W)
  let y := i (yCoord W)
  let φ : K[X] →ₐ[K] A := aeval x
  have hφ : φ.toRingHom.comp (mapRingHom (algebraMap k K)) =
      i.toRingHom.comp (AdjoinRoot.of W.polynomial) := by
    apply Polynomial.ringHom_ext
    · intro a
      change φ ((C a).map (algebraMap k K)) = i (algebraMap k R a)
      rw [map_C, aeval_C]
      exact (IsScalarTower.algebraMap_apply k K A a).symm.trans (i.commutes a).symm
    · change φ ((X : k[X]).map (algebraMap k K)) = x
      rw [map_X, aeval_X]
  have hW : (Wext (K := K) W).polynomial.eval₂ φ y = 0 := by
    rw [Affine.map_polynomial, eval₂_map]
    change eval₂ (φ.toRingHom.comp (mapRingHom (algebraMap k K))) y W.polynomial = _
    rw [hφ]
    exact (hom_eval₂ W.polynomial (AdjoinRoot.of W.polynomial) i.toRingHom (yCoord W)).symm.trans
      ((congrArg i (AdjoinRoot.eval₂_root W.polynomial)).trans (map_zero i))
  let G : S →ₐ[K] A := AdjoinRoot.liftAlgHom _ φ y hW
  have hGX : G (xCoord (Wext (K := K) W)) = x :=
    (AdjoinRoot.liftAlgHom_of _ _ _ _ _).trans (aeval_X x)
  have hGY : G (yCoord (Wext (K := K) W)) = y := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hFG : F.comp G = AlgHom.id K S := by
    apply AlgHom.toRingHom_injective
    apply ringHom_ext_coords (Wext (K := K) W)
    · exact (F.comp G).commutes
    · change F (G (xCoord (Wext (K := K) W))) = xCoord (Wext W)
      rw [hGX, hF, coordinateMap_x]
    · change F (G (yCoord (Wext (K := K) W))) = yCoord (Wext W)
      rw [hGY, hF, coordinateMap_y]
  have hGF : G.comp F = AlgHom.id K A := by
    let eA := Algebra.TensorProduct.liftEquivRight k K R A
    apply eA.symm.injective
    apply AlgHom.toRingHom_injective
    apply ringHom_ext_coords W
    · intro a
      change G (F (i (algebraMap k R a))) = i (algebraMap k R a)
      calc
        G (F (i (algebraMap k R a))) = G (algebraMap k S a) :=
          congrArg G ((hF _).trans ((coordinateMap (K := K) W).commutes a))
        _ = algebraMap k A a := (G.restrictScalars k).commutes a
        _ = i (algebraMap k R a) := (i.commutes a).symm
    · change G (F (i (xCoord W))) = x
      rw [hF, coordinateMap_x, hGX]
    · change G (F (i (yCoord W))) = y
      rw [hF, coordinateMap_y, hGY]
  exact AlgEquiv.ofAlgHom F G hFG hGF

end WeierstrassCurve.Affine
