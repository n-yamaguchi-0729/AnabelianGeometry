module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicRootAmbientField
public import Nyll.AnabelianGeometry.KummerTheory.NormalizedCyclicCoverCoefficientChart
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SharedCyclicCoverChartPoint
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField

/-! # The original arithmetic cyclic lift in the common root field -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- Extending the coefficients commutes with the actual power substitution. -/
theorem ratFuncPowerHom_constantExtension_comm
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] (m : ℕ) (hm : 0 < m) :
    (algebraMap (RatFunc k) (RatFunc κ)).comp (ratFuncPowerHom k m hm).toRingHom =
      (ratFuncPowerHom κ m hm).toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) := by
  apply ratFuncRingHom_eq_of_C_X
  · intro c
    change algebraMap (RatFunc k) (RatFunc κ) (ratFuncPowerHom k m hm (RatFunc.C c)) =
      ratFuncPowerHom κ m hm (algebraMap (RatFunc k) (RatFunc κ) (RatFunc.C c))
    rw [← RatFunc.algebraMap_eq_C, (ratFuncPowerHom k m hm).commutes,
      ← IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc κ),
      IsScalarTower.algebraMap_apply k κ (RatFunc κ), (ratFuncPowerHom κ m hm).commutes]
  · change algebraMap (RatFunc k) (RatFunc κ) (ratFuncPowerHom k m hm RatFunc.X) =
      ratFuncPowerHom κ m hm (algebraMap (RatFunc k) (RatFunc κ) RatFunc.X)
    rw [ratFuncPowerHom_X, map_pow, ratFunc_constantExtension_map_X, ratFuncPowerHom_X]

/-- The original arithmetic cover field uses its native root chart in the
one common ambient field. -/
@[instance_reducible]
def arithmeticCyclicCoverAmbientAlgebra
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    {Y : Scheme} [IsIntegral Y] (C : RatFunc k ≃+* Y.functionField) :
    Algebra Y.functionField Ω :=
  (((algebraMap (RatFunc κ) Ω).comp (algebraMap (RatFunc k) (RatFunc κ))).comp
    C.symm.toRingHom).toAlgebra

/-- On the root chart the arithmetic cover field has the literal common
coefficient embedding into the ambient field. -/
theorem arithmeticCyclicCoverAmbient_map
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    {Y : Scheme} [IsIntegral Y] (C : RatFunc k ≃+* Y.functionField) :
    let : Algebra Y.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C
    (algebraMap Y.functionField Ω).comp C.toRingHom =
      (algebraMap (RatFunc κ) Ω).comp (algebraMap (RatFunc k) (RatFunc κ)) := by
  intro coverAmbient
  apply RingHom.ext
  intro z
  change algebraMap (RatFunc κ) Ω (algebraMap (RatFunc k) (RatFunc κ) (C.symm (C z))) =
    algebraMap (RatFunc κ) Ω (algebraMap (RatFunc k) (RatFunc κ) z)
  rw [C.symm_apply_apply]

/-- Once the arithmetic cover chart exhibits the literal power map, its
ambient embedding agrees on every original base function. -/
theorem rationalConfiguration_cyclicCoverAmbient_square
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [Field Ω] [Algebra k κ]
    [Algebra (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m)
    (W : FiniteEtale (rationalConfigurationOpen s : Scheme)) [IsConnected W] :
    let X := (rationalConfigurationOpen s : Scheme)
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ (C : RatFunc k ≃+* W.left.functionField),
      (∀ z, C.symm (algebraMap X.functionField W.left.functionField
        (rationalConfigurationArithmeticFunctionFieldEquiv k s z)) = ratFuncPowerHom k m hm z) →
      let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
        rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
      let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
      let : Algebra W.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C
      (algebraMap W.left.functionField Ω).comp (algebraMap X.functionField W.left.functionField) =
        algebraMap X.functionField Ω := by
  intro X WIntegral baseToCover C hC baseAmbient originalAmbient coverAmbient
  let B := rationalConfigurationArithmeticFunctionFieldEquiv k s
  let A := algebraMap (RatFunc κ) Ω
  let i := algebraMap (RatFunc k) (RatFunc κ)
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := B.surjective x
  change A (i (C.symm (algebraMap X.functionField W.left.functionField (B z)))) =
    rationalConfigurationGeometricAmbientMap k κ s Ω (i (B.symm (B z)))
  rw [hC, B.symm_apply_apply, rationalConfigurationCyclicBaseAmbient_map]
  exact congrArg A (DFunLike.congr_fun (ratFuncPowerHom_constantExtension_comm k κ m hm) z)

/-- The actual original cover point sits over the original point with
`t = z ^ m` in the same ambient field. The tower and closure refer to these
same embeddings and may therefore be used for absolute representatives. -/
theorem rationalConfiguration_cyclicCoverAmbient_point
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ] [Algebra (RatFunc κ) Ω]
    [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m)
    (W : FiniteEtale (rationalConfigurationOpen s : Scheme)) [IsConnected W] :
    let X := (rationalConfigurationOpen s : Scheme)
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ (C : RatFunc k ≃+* W.left.functionField),
      (∀ z, C.symm (algebraMap X.functionField W.left.functionField
        (rationalConfigurationArithmeticFunctionFieldEquiv k s z)) = ratFuncPowerHom k m hm z) →
      let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
        rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
      let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
      let : Algebra W.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C
      IsScalarTower X.functionField W.left.functionField Ω ∧
      IsAlgClosure W.left.functionField Ω ∧
      W.left.genericExtensionMorphism Ω ≫ W.hom =
        rationalConfigurationArithmeticBasePoint k κ s Ω := by
  intro X WIntegral baseToCover C hC baseAmbient originalAmbient coverAmbient
  let : IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω :=
    rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω s m hm
  have hs := rationalConfigurationOriginalField_suppliers k κ s Ω
  let : IsAlgClosure X.functionField Ω := hs.2.2.2.1
  have hmap := rationalConfiguration_cyclicCoverAmbient_square k κ Ω s m hm W C hC
  let : IsScalarTower X.functionField W.left.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' hmap.symm
  have hclosure : IsAlgClosure W.left.functionField Ω :=
    ⟨IsAlgClosure.isAlgClosed (RatFunc κ),
      Algebra.IsAlgebraic.tower_top (K := X.functionField) W.left.functionField⟩
  have hpoint : W.left.genericExtensionMorphism Ω ≫ W.hom = X.genericExtensionMorphism Ω :=
    genericExtensionMorphism_comp_of_ambientMap (X := X) (Y := W.left) W.hom
      (finiteEtale_hom_denseRange_of_isConnected W) Ω hmap
  exact ⟨inferInstance, hclosure, hpoint.trans hs.2.2.2.2.2.1.symm⟩

end AnabelianGeometry.KummerTheory
