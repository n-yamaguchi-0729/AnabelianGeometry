/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.RootNormalizationInvariants

/-! # The semilinear root action on the actual normalization -/

@[expose] public section

noncomputable section

open Polynomial JacobianVarieties.Kummer

namespace EtaleFundamentalGroups.Kummer

universe u

variable (R L : Type u) [CommRing R] [CommRing L] [Algebra R L]

/-- Map roots of unity along the original coefficient map. -/
def rootOfUnityBaseChange (n : ℕ) : rootsOfUnity n R →* rootsOfUnity n L where
  toFun ζ := ⟨Units.map (algebraMap R L).toMonoidHom ζ.val, by
    apply (mem_rootsOfUnity' n _).mpr
    change (algebraMap R L (ζ.val : R)) ^ n = 1
    rw [← map_pow, (mem_rootsOfUnity' n _).mp ζ.property, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (algebraMap R L).toMonoidHom)
  map_mul' ζ η := by
    apply Subtype.ext
    exact map_mul (Units.map (algebraMap R L).toMonoidHom) ζ.val η.val

/-- Scaling is compatible with the canonical root map into the coefficient
extension, including on the embedded distinguished root. -/
theorem kummerRootScale_rootBaseChange (a : R) (n : ℕ) (ζ : rootsOfUnity n R) :
    let D := AdjoinRoot (X ^ n - C a)
    let b := algebraMap R L a
    let T := AdjoinRoot (X ^ n - C b)
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    ∀ x : D, algebraMap D T (kummerRootScale n a ζ x) =
      kummerRootScale n b (rootOfUnityBaseChange R L n ζ) (algebraMap D T x) := by
  intro D b T aDT
  let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
    (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
  let j := IsScalarTower.toAlgHom R D T
  let σ := (kummerRootScale n b (rootOfUnityBaseChange R L n ζ)).restrictScalars R
  have heq : j.comp (kummerRootScale n a ζ) = σ.comp j := by
    apply AdjoinRoot.algHom_ext
    change algebraMap D T (kummerRootScale n a ζ (AdjoinRoot.root (X ^ n - C a))) =
      kummerRootScale n b (rootOfUnityBaseChange R L n ζ)
        (algebraMap D T (AdjoinRoot.root (X ^ n - C a)))
    rw [kummerRootScale_root, map_mul, rootBaseChangeRootAlgebra_root,
      kummerRootScale_root, rootBaseChangeRootAlgebra_base]
    rfl
  exact DFunLike.congr_fun heq

/-- Restrict the actual root scaling to elements integral over the root
chart, using the semilinear square on the original coefficient maps. -/
def rootNormalizationScaleHom (a : R) (n : ℕ) (ζ : rootsOfUnity n R) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
      (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
    let S := (integralClosure D T).restrictScalars R
    S →ₐ[R] S := by
  intro D T aDT hRDT S
  let δ := kummerRootScale n a ζ
  let σ := kummerRootScale n (algebraMap R L a) (rootOfUnityBaseChange R L n ζ)
  refine ((σ.restrictScalars R).comp S.val).codRestrict S fun x ↦ ?_
  change IsIntegral D (σ (x : T))
  exact IsIntegral.map_of_comp_eq δ.toRingHom σ.toRingHom
    (RingHom.ext (kummerRootScale_rootBaseChange R L a n ζ)) x.property

@[simp] theorem rootNormalizationScaleHom_one (a : R) (n : ℕ) :
    rootNormalizationScaleHom R L a n 1 = AlgHom.id R _ := by
  ext x
  change kummerRootScale n (algebraMap R L a) (rootOfUnityBaseChange R L n 1) (x : _) = (x : _)
  rw [map_one, kummerRootScale_one]
  rfl

theorem rootNormalizationScaleHom_mul (a : R) (n : ℕ) (ζ η : rootsOfUnity n R) :
    rootNormalizationScaleHom R L a n (ζ * η) =
      (rootNormalizationScaleHom R L a n ζ).comp (rootNormalizationScaleHom R L a n η) := by
  ext x
  let b := algebraMap R L a
  let f := rootOfUnityBaseChange R L n
  change kummerRootScale n b (f (ζ * η)) (x : _) =
    kummerRootScale n b (f ζ) (kummerRootScale n b (f η) (x : _))
  rw [map_mul, kummerRootScale_mul]
  rfl

/-- The root scalings act by automorphisms on the actual normalization. -/
def rootNormalizationScalingMulHom (a : R) (n : ℕ) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq
      (fun r ↦ (rootBaseChangeRootAlgebra_base R L n a r).symm)
    let S := (integralClosure D T).restrictScalars R
    rootsOfUnity n R →* (S ≃ₐ[R] S) where
  toFun ζ := AlgEquiv.ofAlgHom (rootNormalizationScaleHom R L a n ζ)
    (rootNormalizationScaleHom R L a n ζ⁻¹)
    (by rw [← rootNormalizationScaleHom_mul, mul_inv_cancel, rootNormalizationScaleHom_one])
    (by rw [← rootNormalizationScaleHom_mul, inv_mul_cancel, rootNormalizationScaleHom_one])
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change rootNormalizationScaleHom R L a n 1 x = x
    rw [rootNormalizationScaleHom_one]
    rfl
  map_mul' ζ η := by
    apply AlgEquiv.ext
    intro x
    change rootNormalizationScaleHom R L a n (ζ * η) x =
      rootNormalizationScaleHom R L a n ζ (rootNormalizationScaleHom R L a n η x)
    rw [rootNormalizationScaleHom_mul]
    rfl

/-- The action on the normalization is semilinear over the same scaling
on the original root chart. -/
theorem rootNormalizationScalingMulHom_algebraMap
    (a : R) (n : ℕ) (ζ : rootsOfUnity n R) :
    let D := AdjoinRoot (X ^ n - C a)
    let T := AdjoinRoot (X ^ n - C (algebraMap R L a))
    let : Algebra D T := rootBaseChangeRootAlgebra R L n a
    let E := integralClosure D T
    ∀ d : D, rootNormalizationScalingMulHom R L a n ζ (algebraMap D E d) =
      algebraMap D E (kummerRootScale n a ζ d) := by
  intro D T aDT E d
  apply Subtype.ext
  exact (kummerRootScale_rootBaseChange R L a n ζ d).symm

end EtaleFundamentalGroups.Kummer
