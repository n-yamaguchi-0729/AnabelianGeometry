/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.InteriorArtinDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Interior arithmetic Frobenius values determine the full ray quotient

Away from the modulus the original local ray factor is the integer value
group. Its order-one class has a canonical image under the original arithmetic
Artin map, and every local Artin value is the corresponding integral power.
The actual interior Artin detection theorem therefore reduces equality of
continuous maps on the full ray quotient to one Frobenius value per interior
place.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [HasPrincipalDivisors k K]

/-- The original arithmetic Artin image of the unique order-one local ray
class at a place outside the modulus. -/
noncomputable def arithmeticRayFrobenius (m : Modulus k K) (v : Place k K) (hv : m v = 0) :
    localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m :=
  localRayAbsoluteArtin m v
    ((unramifiedLocalRayFactorEquiv m v hv).symm (Multiplicative.ofAdd (1 : ℤ)))

/-- At an interior place every actual local Artin value is the normalized
integer-order power of the original arithmetic Frobenius value. -/
theorem localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow
    (m : Modulus k K) (v : Place k K) (hv : m v = 0) (a : RayLocalFactor m v) :
    localRayAbsoluteArtin m v a =
      arithmeticRayFrobenius m v hv ^ (localRayFactorOrder m v a).toAdd := by
  rw [arithmeticRayFrobenius, ← map_zpow]
  apply congrArg (localRayAbsoluteArtin m v)
  apply (unramifiedLocalRayFactorEquiv m v hv).injective
  rw [map_zpow, MulEquiv.apply_symm_apply]
  apply Multiplicative.ext
  change (localRayFactorOrder m v a).toAdd =
    ((Multiplicative.ofAdd (1 : ℤ)) ^ (localRayFactorOrder m v a).toAdd).toAdd
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id, mul_one]

/-- Every original completion uniformizer has this same arithmetic Artin
image, independently of the chosen order-one representative. -/
theorem arithmeticRayFrobenius_eq_artin_of_order_one
    (m : Modulus k K) (v : Place k K) (hv : m v = 0)
    (π : v.adicCompletionˣ) (hπ : (IdeleGroup.localOrder v π).toAdd = 1) :
    arithmeticRayFrobenius m v hv =
      QuotientGroup.mk' (artinRaySubgroup m)
        (absoluteArtin k K (IdeleClassGroup.mk (IdeleGroup.placeIdele v π))) := by
  rw [← localRayAbsoluteArtin_mk m v π,
    localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow m v hv,
    localRayFactorOrder_mk, hπ, zpow_one]

/-- The original arithmetic Frobenius has the degree of the original
residue field over the full constants. -/
theorem rayAbelianDegree_arithmeticRayFrobenius
    (m : Modulus k K) (v : Place k K) (hv : m v = 0) :
    rayAbelianDegree m (arithmeticRayFrobenius m v hv) =
      Multiplicative.ofAdd
        ((v.extendConstants (algebraicClosure k K)).deg : ClassFormation.ZHat) := by
  let E := unramifiedLocalRayFactorEquiv m v hv
  have horder : localRayFactorOrder m v (E.symm (Multiplicative.ofAdd (1 : ℤ))) =
      Multiplicative.ofAdd (1 : ℤ) := E.apply_symm_apply _
  change rayAbelianDegree m (localRayAbsoluteArtin m v
    (E.symm (Multiplicative.ofAdd (1 : ℤ)))) = _
  rw [rayAbelianDegree_localRayAbsoluteArtin, horder]
  simp only [toAdd_ofAdd, one_mul, Int.cast_natCast]

/-- An original degree-one place has Frobenius of normalized degree one.
The finite constant-degree identity supplies this without an additional
full-constant-field assumption. -/
theorem rayAbelianDegree_arithmeticRayFrobenius_of_deg_eq_one
    (m : Modulus k K) (v : Place k K) (hv : m v = 0) (hdegree : v.deg = 1) :
    rayAbelianDegree m (arithmeticRayFrobenius m v hv) =
      Multiplicative.ofAdd (1 : ClassFormation.ZHat) := by
  have h : v.deg = Module.finrank k (algebraicClosure k K) *
      (v.extendConstants (algebraicClosure k K)).deg :=
    Place.deg_forgetConstants (K := k) (v.extendConstants (algebraicClosure k K))
  have hd : (v.extendConstants (algebraicClosure k K)).deg = 1 :=
    Nat.eq_one_of_mul_eq_one_left (h.symm.trans hdegree)
  rw [rayAbelianDegree_arithmeticRayFrobenius, hd, Nat.cast_one]

variable {B : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]

/-- The original arithmetic Frobenius values at all interior places determine
a continuous homomorphism on the whole ray quotient. -/
theorem rayAbelianHom_ext_arithmeticFrobenius
    (m : Modulus k K)
    (f g : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →ₜ* B)
    (hfrob : ∀ (v : Place k K) (hv : m v = 0),
      f (arithmeticRayFrobenius m v hv) = g (arithmeticRayFrobenius m v hv)) : f = g := by
  let q : localAbsoluteAbelianProfinite K →ₜ*
      (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) :=
    { toMonoidHom := QuotientGroup.mk' (artinRaySubgroup m)
      continuous_toFun := QuotientGroup.continuous_mk }
  have hcomp : f.comp q = g.comp q := by
    apply absoluteAbelianHom_ext_interiorArtin m.support
    intro v hv u
    have hvzero : m v = 0 := Finsupp.notMem_support_iff.mp hv
    have hlocal :
        QuotientGroup.mk' (artinRaySubgroup m)
          (absoluteArtin k K (IdeleClassGroup.mk (IdeleGroup.placeIdele v u))) =
        arithmeticRayFrobenius m v hvzero ^ (IdeleGroup.localOrder v u).toAdd := by
      rw [← localRayAbsoluteArtin_mk m v u,
        localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow m v hvzero,
        localRayFactorOrder_mk]
    change f (QuotientGroup.mk' (artinRaySubgroup m)
        (absoluteArtin k K (IdeleClassGroup.mk (IdeleGroup.placeIdele v u)))) =
      g (QuotientGroup.mk' (artinRaySubgroup m)
        (absoluteArtin k K (IdeleClassGroup.mk (IdeleGroup.placeIdele v u))))
    rw [hlocal, map_zpow, map_zpow, hfrob v hvzero]
  apply DFunLike.ext
  intro a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup m) a
  exact DFunLike.congr_fun hcomp b

end FunctionField.RayClass
