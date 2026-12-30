/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
public import Mathlib.RingTheory.RingHom.StandardSmooth

/-! # Kummer roots of an étale coordinate on a relative curve -/

@[expose] public section

noncomputable section

open Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Adjoining an `n`th root of the coordinate on the affine line gives an
affine line with the new root as coordinate. The old coordinate becomes
the `n`th power of the new one. -/
def affineLineAdjoinRootEquiv (B : Type u) [CommRing B] (n : ℕ) :
    AdjoinRoot (X ^ n - C (X : B[X])) ≃+* B[X] := by
  let P := X ^ n - C (X : B[X])
  let pow : B[X] →+* B[X] := eval₂RingHom C (X ^ n)
  have hP : P.eval₂ pow X = 0 := by simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      coe_eval₂RingHom, sub_self, pow, P]
  let f : AdjoinRoot P →+* B[X] := AdjoinRoot.lift pow X hP
  let g : B[X] →+* AdjoinRoot P :=
    eval₂RingHom ((AdjoinRoot.of P).comp C) (AdjoinRoot.root P)
  have hgX : g X = AdjoinRoot.root P := by simp only [coe_eval₂RingHom, eval₂_X, g]
  have hfroot : f (AdjoinRoot.root P) = X := AdjoinRoot.lift_root hP
  have hcoeff (b : B) : f (AdjoinRoot.of P (C b)) = C b := by
      simp only [AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_C, f, pow]
  have hpow : AdjoinRoot.root P ^ n = AdjoinRoot.of P X := by
    have h := AdjoinRoot.eval₂_root P
    simpa only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h
  have hfg : f.comp g = RingHom.id B[X] := by
    apply Polynomial.ringHom_ext
    · intro b
      simpa [g] using hcoeff b
    · simpa only [RingHom.comp_apply, RingHom.id_apply, hgX] using hfroot
  have hgf : g.comp f = RingHom.id (AdjoinRoot P) := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro b
        simp only [RingHom.coe_comp, coe_eval₂RingHom, Function.comp_apply, hcoeff, eval₂_C,
            RingHomCompTriple.comp_eq, g]
      · simpa [f, pow, hgX] using hpow
    · simp only [RingHom.comp_apply, RingHom.id_apply, hfroot, hgX]
  exact RingEquiv.ofRingHom f g hfg hgf

@[simp] theorem affineLineAdjoinRootEquiv_symm_X (B : Type u) [CommRing B] (n : ℕ) :
    (affineLineAdjoinRootEquiv B n).symm X = AdjoinRoot.root (X ^ n - C (X : B[X])) := by
  simp only [affineLineAdjoinRootEquiv, RingEquiv.ofRingHom_symm, RingEquiv.ofRingHom_apply,
      coe_eval₂RingHom, eval₂_X]

@[simp] theorem affineLineAdjoinRootEquiv_symm_C {B : Type u} [CommRing B] (n : ℕ) (b : B) :
    (affineLineAdjoinRootEquiv B n).symm (C b) = AdjoinRoot.of (X ^ n - C (X : B[X])) (C b) := by
  simp only [affineLineAdjoinRootEquiv, RingEquiv.ofRingHom_symm, RingEquiv.ofRingHom_apply,
      coe_eval₂RingHom, eval₂_C, RingHom.coe_comp, Function.comp_apply]

/-- If `A` is étale over the affine line, the actual root chart is étale
over the new affine line. Its coordinate is the distinguished root of
the defining equation on the original chart. -/
theorem etale_adjoinRoot_of_etale_coordinate
    (B A : Type u) [CommRing B] [CommRing A] [Algebra B[X] A]
    [Algebra.Etale B[X] A] (n : ℕ) :
    let t := algebraMap B[X] A X
    let W := AdjoinRoot (X ^ n - C (X : B[X]))
    let D := AdjoinRoot (X ^ n - C t)
    let : Algebra W D := rootBaseChangeRootAlgebra B[X] A n X
    let a := (algebraMap W D).comp (affineLineAdjoinRootEquiv B n).symm.toRingHom
    a.Etale ∧ a X = AdjoinRoot.root (X ^ n - C t) := by
  intro t W D al a
  have : Algebra.Etale W D :=
    Algebra.Etale.of_equiv (rootBaseChangeOverRootAlgEquiv B[X] A n X)
  refine ⟨?_, ?_⟩
  · apply RingHom.Etale.stableUnderComposition
    · exact RingHom.Etale.of_bijective (affineLineAdjoinRootEquiv B n).symm.bijective
    · exact RingHom.etale_algebraMap.mpr ‹Algebra.Etale W D›
  · change algebraMap W D ((affineLineAdjoinRootEquiv B n).symm X) = _
    rw [affineLineAdjoinRootEquiv_symm_X]
    exact rootBaseChangeRootAlgebra_root B[X] A n X

/-- Taking the root of an étale coordinate preserves smoothness over the
original base. The structure map here is the coefficient map inherited
from the original affine chart. -/
theorem smooth_adjoinRoot_of_etale_coordinate
    (B A : Type u) [CommRing B] [CommRing A] [Algebra B A] [Algebra B[X] A]
    [IsScalarTower B B[X] A] [Algebra.Etale B[X] A] (n : ℕ) :
    Algebra.Smooth B (AdjoinRoot (X ^ n - C (algebraMap B[X] A X))) := by
  let t := algebraMap B[X] A X
  let W := AdjoinRoot (X ^ n - C (X : B[X]))
  let D := AdjoinRoot (X ^ n - C t)
  let : Algebra W D := rootBaseChangeRootAlgebra B[X] A n X
  let a := (algebraMap W D).comp (affineLineAdjoinRootEquiv B n).symm.toRingHom
  have hc : a.comp C = algebraMap B D := by
    ext b
    change algebraMap W D ((affineLineAdjoinRootEquiv B n).symm (C b)) = algebraMap B D b
    rw [affineLineAdjoinRootEquiv_symm_C]
    change algebraMap W D (algebraMap B[X] W (C b)) = algebraMap B D b
    rw [rootBaseChangeRootAlgebra_base]
    rw [IsScalarTower.algebraMap_apply B A D, IsScalarTower.algebraMap_apply B B[X] A]
    rfl
  apply RingHom.smooth_algebraMap.mp
  change (algebraMap B D).Smooth
  rw [← hc]
  apply RingHom.Smooth.stableUnderComposition
  · exact RingHom.smooth_algebraMap.mpr
      (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B (Fin 1)))
  · exact ((RingHom.etale_iff_formallyUnramified_and_smooth a).mp
      (etale_adjoinRoot_of_etale_coordinate B A n).1).2

end EtaleFundamentalGroups.Kummer
