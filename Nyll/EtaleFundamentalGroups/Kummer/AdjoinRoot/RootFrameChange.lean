/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdjoinRoot

/-! # Changing the local frame of a cyclic Kummer cover -/

@[expose] public section

open Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u v

variable {R : Type u} [CommRing R] (n : ℕ)

private theorem rootFrame_pow (a : R) :
    AdjoinRoot.root (X ^ n - C a) ^ n = algebraMap R (AdjoinRoot (X ^ n - C a)) a := by
  have h := AdjoinRoot.eval₂_root (X ^ n - C a)
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

/-- The transition on the root algebra when the new frame is `w` times the old frame. -/
noncomputable def kummerChangeFrameHom (a b : R) (w : Rˣ) (h : b = (w : R) ^ n * a) :
    AdjoinRoot (X ^ n - C b) →ₐ[R] AdjoinRoot (X ^ n - C a) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _)
    (algebraMap R _ (w : R) * AdjoinRoot.root _) (by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, mul_pow, ← map_pow, rootFrame_pow n a]
      change algebraMap R _ ((w : R) ^ n) * algebraMap R _ a - algebraMap R _ b = 0
      rw [← map_mul, ← h, sub_self])

@[simp]
theorem kummerChangeFrameHom_root (a b : R) (w : Rˣ) (h : b = (w : R) ^ n * a) :
    kummerChangeFrameHom n a b w h (AdjoinRoot.root (X ^ n - C b)) =
      algebraMap R _ (w : R) * AdjoinRoot.root (X ^ n - C a) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The identity frame change induces the identity of the root algebra. -/
theorem kummerChangeFrameHom_one (a : R) (h : a = ((1 : Rˣ) : R) ^ n * a) :
    kummerChangeFrameHom n a a 1 h = AlgHom.id R _ := by
  apply AdjoinRoot.algHom_ext
  rw [kummerChangeFrameHom_root, AlgHom.id_apply, Units.val_one, map_one, one_mul]

/-- The transition maps satisfy the cocycle given by multiplication of frame ratios. -/
theorem kummerChangeFrameHom_comp (a b c : R) (w v : Rˣ)
    (hab : b = (w : R) ^ n * a) (hbc : c = (v : R) ^ n * b)
    (hac : c = ((v * w : Rˣ) : R) ^ n * a) :
    (kummerChangeFrameHom n a b w hab).comp (kummerChangeFrameHom n b c v hbc) =
      kummerChangeFrameHom n a c (v * w) hac := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, kummerChangeFrameHom_root, map_mul, AlgHom.commutes,
    Units.val_mul, mul_assoc]

/-- Changing a frame gives an isomorphism on the same overlap. -/
noncomputable def kummerChangeFrameAlgEquiv (a b : R) (w : Rˣ) (h : b = (w : R) ^ n * a) :
    AdjoinRoot (X ^ n - C b) ≃ₐ[R] AdjoinRoot (X ^ n - C a) := by
  have hInv : a = (↑(w⁻¹) : R) ^ n * b := by
    calc
      a = ((↑(w⁻¹) : R) * ↑w) ^ n * a := by simp only [Units.inv_mul, one_pow, one_mul]
      _ = (↑(w⁻¹) : R) ^ n * b := by rw [mul_pow, mul_assoc, ← h]
  refine AlgEquiv.ofAlgHom (kummerChangeFrameHom n a b w h)
    (kummerChangeFrameHom n b a w⁻¹ hInv) ?_ ?_
  · apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, kummerChangeFrameHom_root, map_mul, AlgHom.commutes,
      kummerChangeFrameHom_root, ← mul_assoc, ← map_mul, AlgHom.id_apply]
    simp only [AdjoinRoot.algebraMap_eq, Units.inv_mul, map_one, one_mul]
  · apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, kummerChangeFrameHom_root, map_mul, AlgHom.commutes,
      kummerChangeFrameHom_root, ← mul_assoc, ← map_mul, AlgHom.id_apply]
    simp only [AdjoinRoot.algebraMap_eq, Units.mul_inv, map_one, one_mul]

@[simp]
theorem kummerChangeFrameAlgEquiv_root (a b : R) (w : Rˣ) (h : b = (w : R) ^ n * a) :
    kummerChangeFrameAlgEquiv n a b w h (AdjoinRoot.root (X ^ n - C b)) =
      algebraMap R _ (w : R) * AdjoinRoot.root (X ^ n - C a) :=
  kummerChangeFrameHom_root n a b w h

variable {S : Type v} [CommRing S]

/-- Transition to the root algebra on a smaller chart or on a base-change chart. -/
noncomputable def kummerRootCoefficientMap (f : R →+* S) (a : R) :
    AdjoinRoot (X ^ n - C a) →+* AdjoinRoot (X ^ n - C (f a)) :=
  AdjoinRoot.map f _ _ (by rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C])

@[simp]
theorem kummerRootCoefficientMap_root (f : R →+* S) (a : R) :
    kummerRootCoefficientMap n f a (AdjoinRoot.root (X ^ n - C a)) =
      AdjoinRoot.root (X ^ n - C (f a)) :=
  AdjoinRoot.map_root _ _ _ _

@[simp]
theorem kummerRootCoefficientMap_algebraMap (f : R →+* S) (a r : R) :
    kummerRootCoefficientMap n f a (algebraMap R (AdjoinRoot (X ^ n - C a)) r) =
      algebraMap S (AdjoinRoot (X ^ n - C (f a))) (f r) := by
  simp only [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.map_of _ _ _ _ _

/-- The coefficient relation between frames persists under restriction. -/
theorem kummerFrameCoefficient_map (f : R →+* S)
    (a b : R) (w : Rˣ) (h : b = (w : R) ^ n * a) :
    f b = ((w.map f.toMonoidHom : Sˣ) : S) ^ n * f a := by
  change f b = f (w : R) ^ n * f a
  rw [h, map_mul, map_pow]

/-- Local frame transitions commute with restriction and arbitrary scalar extension. -/
theorem kummerChangeFrameHom_map (f : R →+* S)
    (a b : R) (w : Rˣ) (h : b = (w : R) ^ n * a) :
    (kummerRootCoefficientMap n f a).comp (kummerChangeFrameHom n a b w h).toRingHom =
      (kummerChangeFrameHom n (f a) (f b) (w.map f.toMonoidHom)
        (kummerFrameCoefficient_map n f a b w h)).toRingHom.comp
        (kummerRootCoefficientMap n f b) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    change
      kummerRootCoefficientMap n f a
        (kummerChangeFrameHom n a b w h (AdjoinRoot.of _ r)) =
      kummerChangeFrameHom n (f a) (f b) (w.map f.toMonoidHom)
        (kummerFrameCoefficient_map n f a b w h)
        (kummerRootCoefficientMap n f b (AdjoinRoot.of _ r))
    simp only [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, kummerRootCoefficientMap_algebraMap]
  · change
      kummerRootCoefficientMap n f a
        (kummerChangeFrameHom n a b w h (AdjoinRoot.root _)) =
      kummerChangeFrameHom n (f a) (f b) (w.map f.toMonoidHom)
        (kummerFrameCoefficient_map n f a b w h)
        (kummerRootCoefficientMap n f b (AdjoinRoot.root _))
    simp only [kummerChangeFrameHom_root, map_mul, kummerRootCoefficientMap_algebraMap,
      kummerRootCoefficientMap_root]
    rfl

end EtaleFundamentalGroups.Kummer
