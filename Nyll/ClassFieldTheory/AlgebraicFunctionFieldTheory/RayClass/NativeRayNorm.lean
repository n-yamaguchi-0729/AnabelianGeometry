/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Norm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.AbsoluteArtinNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.OnePlaceNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.NormDivisor
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding

/-! # Norms and arithmetic Frobenius on native ray quotients -/

@[expose] public section

noncomputable section

open AlgebraicCurve
open scoped AlgebraicCurve.Place

namespace FunctionField.RayClass

section FiniteExtension

variable {k K L : Type*} [Field k] [Finite k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [FiniteDimensional K L]

variable [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]

section NativeNorm

variable [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]

/-- The original cross-closure Galois restriction sends the actual upstairs
ray Artin subgroup into the downstairs subgroup, by the actual finite norm. -/
theorem nativeAbsoluteAbelianMap_mem_artinRaySubgroup (m : Modulus k K)
    {z : LocalClassFieldTheory.localAbsoluteAbelianProfinite L}
    (hz : z ∈ artinRaySubgroup (pullbackDivisor L m)) :
    nativeAbsoluteAbelianMap (algebraMap K L) z ∈ artinRaySubgroup m := by
  obtain ⟨c, hc, rfl⟩ := hz
  refine ⟨IdeleClassGroup.finiteNorm (K := K) c,
    finiteNorm_mem_rayClassSubgroup m hc, ?_⟩
  exact (absoluteArtin_finiteNorm k K L c).symm

/-- The native ray norm induced by the original absolute Galois restriction.
Its well-definedness follows from the original finite norm reciprocity. -/
noncomputable def nativeRayNorm (m : Modulus k K) :
    (LocalClassFieldTheory.localAbsoluteAbelianProfinite L ⧸
      artinRaySubgroup (pullbackDivisor L m)) →ₜ*
        (LocalClassFieldTheory.localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) :=
  { toMonoidHom := QuotientGroup.map (artinRaySubgroup (pullbackDivisor L m))
      (artinRaySubgroup m) (nativeAbsoluteAbelianMap (algebraMap K L)).toMonoidHom
      (fun _ hz => nativeAbsoluteAbelianMap_mem_artinRaySubgroup m hz)
    continuous_toFun := by
      rw [← (QuotientGroup.isOpenQuotientMap_mk
        (N := artinRaySubgroup (pullbackDivisor L m))).continuous_comp_iff]
      exact QuotientGroup.continuous_mk.comp
        (nativeAbsoluteAbelianMap (algebraMap K L)).continuous_toFun }

/-- The native ray norm keeps the original absolute Galois representative. -/
theorem nativeRayNorm_mk (m : Modulus k K)
    (z : LocalClassFieldTheory.localAbsoluteAbelianProfinite L) :
    nativeRayNorm (L := L) m
        (QuotientGroup.mk' (artinRaySubgroup (pullbackDivisor L m)) z) =
      QuotientGroup.mk' (artinRaySubgroup m)
        (nativeAbsoluteAbelianMap (algebraMap K L) z) := rfl

/-- An upstairs interior Frobenius maps to the exact inertia-degree power
of its downstairs Frobenius. In residue degree one this gives equality
without cancellation of any power or torsion hypothesis. -/
theorem nativeRayNorm_arithmeticFrobenius (m : Modulus k K)
    (w : Place k L) (hw : m (w.restrict K) = 0) :
    nativeRayNorm (L := L) m
        (arithmeticRayFrobenius (pullbackDivisor L m) w
          (by rw [pullbackDivisor_apply, hw, mul_zero])) =
      arithmeticRayFrobenius m (w.restrict K) hw ^ w.inertiaDeg K := by
  let π : w.adicCompletionˣ := RestrictedProduct.DiscreteValuation.chosenLocalOrderSection
    w.adicCompletion (w.heightOneSpectrum.valuedAdicCompletion_surjective L) 1
  have hπ : (IdeleGroup.localOrder w π).toAdd = 1 :=
    RestrictedProduct.DiscreteValuation.localOrder_chosenLocalOrderSection _ _ 1
  have hnorm : IdeleClassGroup.finiteNorm (K := K)
      (IdeleClassGroup.mk (IdeleGroup.placeIdele w π)) =
      IdeleClassGroup.mk (IdeleGroup.norm (K := K) (IdeleGroup.placeIdele w π)) :=
    IdeleClassGroup.finiteNorm_mk (K := K) (IdeleGroup.placeIdele w π)
  rw [arithmeticRayFrobenius_eq_artin_of_order_one _ w _ π hπ,
    nativeRayNorm_mk, absoluteArtin_finiteNorm k K L,
    hnorm, IdeleGroup.norm_placeIdele,
    ← localRayAbsoluteArtin_mk,
    localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow _ (w.restrict K) hw,
    localRayFactorOrder_mk, IdeleGroup.localOrder_localNorm_of_finite,
    hπ, mul_one, zpow_natCast]

end NativeNorm

end FiniteExtension

end FunctionField.RayClass
