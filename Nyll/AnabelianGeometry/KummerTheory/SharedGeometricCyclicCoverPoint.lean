module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.SharedArithmeticCyclicCoverPoint
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteDivisorialFiniteQuotientCompatibility

/-! # The original geometric cyclic lift in the common root field -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricConstantAlgebra

/-- The native geometric cover chart identifies its root with the common
coordinate in the fixed ambient field. -/
@[instance_reducible]
def geometricCyclicCoverAmbientAlgebra
    (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω]
    {G : Scheme} [IsIntegral G] (C : RatFunc κ ≃+* G.functionField) :
    Algebra G.functionField Ω :=
  ((algebraMap (RatFunc κ) Ω).comp C.symm.toRingHom).toAlgebra

/-- The cover's actual fiber embedding is the common root-chart embedding. -/
def NativeCyclicAmbientChart
    (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω] [IsSepClosed Ω]
    {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    [Algebra Y.functionField Ω]
    (G : FiniteEtale Y) [IsConnected G]
    (v : (fiber (Y.genericExtensionMorphism Ω)).obj G) :
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    (RatFunc κ ≃+* G.left.functionField) → Prop := by
  intro integral C
  exact finiteEtaleFiberPointFunctionFieldAlgebra G v = geometricCyclicCoverAmbientAlgebra κ Ω C

/-- The ambient embedding of the original geometric cover chart is the
literal common root coordinate map. -/
theorem geometricCyclicCoverAmbient_map
    (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω]
    {G : Scheme} [IsIntegral G] (C : RatFunc κ ≃+* G.functionField) :
    let : Algebra G.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C
    (algebraMap G.functionField Ω).comp C.toRingHom = algebraMap (RatFunc κ) Ω := by
  intro coverAmbient
  apply RingHom.ext
  intro z
  change algebraMap (RatFunc κ) Ω (C.symm (C z)) = algebraMap (RatFunc κ) Ω z
  rw [C.symm_apply_apply]

/-- The original geometric cover and its base use the same ambient field.
The point is the native lift above the same original power chart. -/
theorem rationalConfiguration_geometricCyclicCoverAmbient_point
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ] [Algebra (RatFunc κ) Ω]
    [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m)
    (W : FiniteEtale (originalFieldGeometricScheme k κ s)) [IsConnected W] :
    let Y := originalFieldGeometricScheme k κ s
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra Y.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ (C : RatFunc κ ≃+* W.left.functionField),
      (∀ z, C.symm (algebraMap Y.functionField W.left.functionField
        (rationalConfigurationGeometricFunctionFieldEquiv k κ s z)) = ratFuncPowerHom κ m hm z) →
      let : Algebra Y.functionField Ω := rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
      let : Algebra W.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C
      IsScalarTower Y.functionField W.left.functionField Ω ∧
      IsAlgClosure W.left.functionField Ω ∧
      W.left.genericExtensionMorphism Ω ≫ W.hom = Y.genericExtensionMorphism Ω := by
  intro Y WIntegral baseToCover C hC baseAmbient coverAmbient
  let B := rationalConfigurationGeometricFunctionFieldEquiv k κ s
  let A := algebraMap (RatFunc κ) Ω
  have hmap : (algebraMap W.left.functionField Ω).comp
      (algebraMap Y.functionField W.left.functionField) = algebraMap Y.functionField Ω := by
    apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := B.surjective x
    change A (C.symm (algebraMap Y.functionField W.left.functionField (B z))) =
      rationalConfigurationGeometricAmbientMap k κ s Ω z
    rw [hC, rationalConfigurationCyclicBaseAmbient_map, RingHom.comp_apply]
    rfl
  let : IsScalarTower Y.functionField W.left.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' hmap.symm
  let : IsAlgClosure Y.functionField Ω :=
    rationalConfigurationCyclicBaseAmbient_isAlgClosure k κ Ω s m hm
  have hclosure : IsAlgClosure W.left.functionField Ω :=
    ⟨IsAlgClosure.isAlgClosed (RatFunc κ),
      Algebra.IsAlgebraic.tower_top (K := Y.functionField) W.left.functionField⟩
  have hpoint : W.left.genericExtensionMorphism Ω ≫ W.hom = Y.genericExtensionMorphism Ω :=
    genericExtensionMorphism_comp_of_ambientMap (X := Y) (Y := W.left) W.hom
      (finiteEtale_hom_denseRange_of_isConnected W) Ω hmap
  exact ⟨inferInstance, hclosure, hpoint⟩

/-- If the actual geometric and arithmetic native cover charts are aligned
on coefficients, the two points in the common root field are aligned under
the actual geometric-to-arithmetic morphism. -/
theorem geometricCyclicCoverAmbient_arithmetic_point
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    {A G : Scheme} [IsIntegral A] [IsIntegral G]
    (f : G ⟶ A) (hf : DenseRange f)
    (C₀ : RatFunc k ≃+* A.functionField) (C : RatFunc κ ≃+* G.functionField)
    (hC : C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
      (f.denseFieldMap hf).comp C₀.toRingHom) :
    let : Algebra A.functionField G.functionField := (f.denseFieldMap hf).toAlgebra
    let : Algebra A.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀
    let : Algebra G.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C
    IsScalarTower A.functionField G.functionField Ω ∧
      G.genericExtensionMorphism Ω ≫ f = A.genericExtensionMorphism Ω := by
  intro arithmeticToGeometric arithmeticAmbient geometricAmbient
  have hmap : (algebraMap G.functionField Ω).comp (f.denseFieldMap hf) =
      algebraMap A.functionField Ω := by
    apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := C₀.surjective x
    have hz : C (algebraMap (RatFunc k) (RatFunc κ) z) = f.denseFieldMap hf (C₀ z) :=
      DFunLike.congr_fun hC z
    rw [RingHom.comp_apply, ← hz]
    exact (DFunLike.congr_fun (geometricCyclicCoverAmbient_map κ Ω C)
      (algebraMap (RatFunc k) (RatFunc κ) z)).trans
        (DFunLike.congr_fun (arithmeticCyclicCoverAmbient_map k κ Ω C₀) z).symm
  exact ⟨IsScalarTower.of_algebraMap_eq' hmap.symm,
    genericExtensionMorphism_comp_of_ambientMap f hf Ω hmap⟩

/-- The geometric fiber point already paired with the arithmetic fiber
point uses the common root embedding, provided its geometric root chart
extends the arithmetic root chart and its constants have the fixed embedding. -/
theorem geometricCyclicCoverAmbient_eq_of_matched_arithmetic
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    {A G : Scheme} [IsIntegral A] [IsIntegral G] [Algebra κ G.functionField]
    (C₀ : RatFunc k ≃+* A.functionField) (C : RatFunc κ ≃ₐ[κ] G.functionField)
    (f : A.functionField →+* G.functionField) (j : G.functionField →+* Ω)
    (hC : C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) = f.comp C₀.toRingHom)
    (harith : j.comp f =
      let : Algebra A.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀
      algebraMap A.functionField Ω)
    (hconst : j.comp (algebraMap κ G.functionField) =
      (algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ))) :
    j.toAlgebra = geometricCyclicCoverAmbientAlgebra κ Ω C.toRingEquiv := by
  have h : j.comp C.toRingHom = algebraMap (RatFunc κ) Ω := by
    apply ratFuncRingHom_eq_of_C_X
    · intro c
      change j (C (RatFunc.C c)) = algebraMap (RatFunc κ) Ω (RatFunc.C c)
      rw [← RatFunc.algebraMap_eq_C, C.commutes]
      exact DFunLike.congr_fun hconst c
    · let i := algebraMap (RatFunc k) (RatFunc κ)
      have hX : i RatFunc.X = RatFunc.X := ratFunc_constantExtension_map_X
      have hc : C (i RatFunc.X) = f (C₀ RatFunc.X) := DFunLike.congr_fun hC RatFunc.X
      change j (C RatFunc.X) = algebraMap (RatFunc κ) Ω RatFunc.X
      rw [← hX, hc]
      exact (DFunLike.congr_fun harith (C₀ RatFunc.X)).trans
        (DFunLike.congr_fun (arithmeticCyclicCoverAmbient_map k κ Ω C₀) RatFunc.X)
  apply Algebra.algebra_ext
  intro x
  obtain ⟨z, rfl⟩ := C.surjective x
  change j (C z) = algebraMap (RatFunc κ) Ω (C.symm (C z))
  rw [C.symm_apply_apply]
  exact DFunLike.congr_fun h z

/-- Every native geometric lift above the common power point has the fixed
coefficient embedding. This follows from its original base-field linearity. -/
theorem rationalConfiguration_geometricCyclicFiber_constants
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ] [Algebra (RatFunc κ) Ω] [IsSepClosed Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m)
    (W : FiniteEtale (originalFieldGeometricScheme k κ s)) [IsConnected W] :
    let Y := originalFieldGeometricScheme k κ s
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra Y.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let : Algebra κ W.left.functionField :=
      ((algebraMap Y.functionField W.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    let : Algebra Y.functionField Ω := rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
    ∀ w : (fiber (Y.genericExtensionMorphism Ω)).obj W,
      (finiteEtaleFiberPointFunctionFieldAlgHom W w).toRingHom.comp
          (algebraMap κ W.left.functionField) =
        (algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ)) := by
  intro Y WIntegral baseToCover coverConstants baseAmbient w
  let j := finiteEtaleFiberPointFunctionFieldAlgHom W w
  apply RingHom.ext
  intro c
  change j (algebraMap Y.functionField W.left.functionField (algebraMap κ Y.functionField c)) =
    algebraMap (RatFunc κ) Ω (algebraMap κ (RatFunc κ) c)
  rw [j.commutes]
  exact DFunLike.congr_fun (rationalConfigurationCyclicBaseAmbient_constants k κ Ω s m hm) c

end AnabelianGeometry.KummerTheory
