/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DegreeOneRayNaturality
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayBaseChange
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Lean.Elab.Tactic.Omega

/-! # Arithmetic Frobenius under a degree-one ray map -/

@[expose] public section

universe u v w

noncomputable section

namespace FunctionField.RayClass

open AlgebraicCurve LocalClassFieldTheory

variable (k : Type u) (K : Type v) (F : Type w)
  [Field k] [Finite k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  [FiniteDimensional K F] [IsGalois K F]
  [HasPrincipalDivisors k K] [HasPrincipalDivisors k F]
  [Algebra K (SeparableClosure F)] [IsScalarTower K F (SeparableClosure F)]
  (hKF : Module.finrank K F = 1)
  (eΩ : SeparableClosure F ≃ₐ[K] SeparableClosure K)

variable (m : Modulus k K) (n : Modulus k F)
  (hm : ∀ v, m v ≤ 1) (hn : reindexAlongPlaces F m = n)

/-- The actual native degree-one map carries each original interior
Frobenius to the Frobenius of its unique place above. -/
theorem degreeOneRayHom_arithmeticFrobenius
    (w : Place k F) (hw : m (w.restrict K) = 0) :
    degreeOneRayHom k K F hKF eΩ m n hm hn
        (arithmeticRayFrobenius m (w.restrict K) hw) =
      arithmeticRayFrobenius n w
        ((congrArg (fun d : Modulus k F => d w) hn).symm.trans hw) := by
  subst n
  have hsurj : Function.Surjective (algebraMap K F) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hKF).2
  have hrestrict : Function.Injective (fun z : Place k F => z.restrict K) := by
    intro z z' h
    change z.restrict K = z'.restrict K at h
    apply Place.ext
    apply ValuationSubring.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change x ∈ (z.restrict K).toValuationSubring ↔
      x ∈ (z'.restrict K).toValuationSubring
    rw [h]
  have he : w.ramificationIndex K = 1 := by
    obtain ⟨y, hy⟩ := w.exists_ord_eq_one
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ≠ 0 := by
      intro hx
      rw [hx, map_zero, Place.ord_zero] at hy
      exact zero_ne_one hy
    have hle := w.ramificationIndex_le_ord hx (hy.symm ▸ Int.zero_lt_one)
    have hpos := w.ramificationIndex_pos (F := K)
    rw [hy] at hle
    omega
  let a := (unramifiedLocalRayFactorEquiv m (w.restrict K) hw).symm
    (Multiplicative.ofAdd (1 : ℤ))
  let n := reindexAlongPlaces F m
  let b := localRayBaseChange (L := F) m w a
  have hsingle : restrictedRayBaseChange (L := F) m
      (localRayToRestrictedProduct m (w.restrict K) a) =
      localRayToRestrictedProduct n w b := by
    apply RestrictedProduct.ext
    intro z
    change restrictedRayBaseChange (L := F) m
        (localRayToRestrictedProduct m (w.restrict K) a) z =
      localRayToRestrictedProduct n w b z
    by_cases hzw : z = w
    · subst z
      rw [restrictedRayBaseChange_apply, localRayToRestrictedProduct_same,
        localRayToRestrictedProduct_same]
    · have hz : z.restrict K ≠ w.restrict K := fun h => hzw (hrestrict h)
      rw [restrictedRayBaseChange_apply,
        localRayToRestrictedProduct_of_ne m (w.restrict K) (z.restrict K) a hz,
        map_one, localRayToRestrictedProduct_of_ne n w z b hzw]
  have horder : (localRayFactorOrder n w b).toAdd = 1 := by
    rw [localRayFactorOrder_baseChange, he, Nat.cast_one, one_mul]
    exact congrArg Multiplicative.toAdd
      ((unramifiedLocalRayFactorEquiv m (w.restrict K) hw).apply_symm_apply _)
  have hsquare := restrictedProductAbsoluteArtin_degreeOne k K F hKF eΩ m n hm rfl
    (localRayToRestrictedProduct m (w.restrict K) a)
  change restrictedProductAbsoluteArtin n
      (restrictedRayBaseChange (L := F) m
        (localRayToRestrictedProduct m (w.restrict K) a)) =
    degreeOneRayHom k K F hKF eΩ m n hm rfl
      (arithmeticRayFrobenius m (w.restrict K) hw) at hsquare
  rw [← hsquare, hsingle]
  change localRayAbsoluteArtin n w b = arithmeticRayFrobenius n w hw
  rw [localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow n w hw, horder, zpow_one]

end FunctionField.RayClass
