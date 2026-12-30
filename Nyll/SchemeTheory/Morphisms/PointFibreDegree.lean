/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Nyll.SchemeTheory.Morphisms.PointFibreSections
public import Nyll.SchemeTheory.RingTheory.GenericFiber.Finite
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreDegree

/-! # Computing a point count using the global function-field extension -/

public section

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.PointFibre

open Scheme.TwoAffineOpenCover Algebra.FiniteFibre

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {K : Type u} [Field K]
  [IsAlgClosed K] (s : X ⟶ Spec (CommRingCat.of K)) {t : Y ⟶ Spec (CommRingCat.of K)}
  (f : X ⟶ Y) [Smooth s] [Smooth t]

/-- At a finite chart, the generic degree is intrinsic, even if another chart is
needed to calculate the number of points in a second fibre. -/
theorem chart_count (hf : f ≫ t = s) (hd : DenseRange f)
    {U : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen (f ⁻¹ᵁ U))
    [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (hfin : (f.app U).hom.Finite) :
    let := algebraOfHom t U
    let := algebraOfHom s (f ⁻¹ᵁ U)
    let := (f.app U).hom.toAlgebra
    let := (f.denseFieldMap hd).toAlgebra
    ∀ (q : Γ(Y, U) →ₐ[K] K) [Finite (Points Γ(X, f ⁻¹ᵁ U) q K)],
      Nat.card (Points Γ(X, f ⁻¹ᵁ U) q K) ≤ Module.finrank Y.functionField X.functionField ∧
      (Nat.card (Points Γ(X, f ⁻¹ᵁ U) q K) = Module.finrank Y.functionField X.functionField ↔
        ∀ x : Points Γ(X, f ⁻¹ᵁ U) q K, Subsingleton (Lifts x)) := by
  intro alg₁ alg₂ alg₃ alg₄ q hq
  let A := Γ(Y, U)
  let B := Γ(X, f ⁻¹ᵁ U)
  let L := Y.functionField
  let E := X.functionField
  let : Algebra A L := (Y.germToFunctionField U).hom.toAlgebra
  let : Algebra B E := (X.germToFunctionField (f ⁻¹ᵁ U)).hom.toAlgebra
  let : Algebra A E := ((algebraMap L E).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B E :=
    IsScalarTower.of_algebraMap_eq' (f.functionFieldMap_comp_germToFunctionField hd U)
  have : IsFractionRing A L := functionField_isFractionRing_of_isAffineOpen Y U hu
  have : IsFractionRing B E := functionField_isFractionRing_of_isAffineOpen X _ hv
  have : IsIntegrallyClosed A := chart_normal t hu
  have : IsScalarTower K A B := chart_tower s f hf U
  have : Algebra.Smooth K B := chart_smooth s hv
  have : Module.Finite A B := hfin
  have : FaithfulSMul A B := FaithfulSMul.of_field_isFractionRing A B L E
  have : Module.IsTorsionFree A B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective A B)
  let e : (L ⊗[A] B) ≃ₐ[L] E := EtaleFundamentalGroups.finiteGenericFiberAlgEquiv
  have : Module.Finite L E := Module.Finite.equiv e.toLinearEquiv
  exact ⟨card_le L E (q := q) (fun x : Points B q K => x) Function.injective_id,
    card_eq_iff L E q⟩

end AlgebraicGeometry.PointFibre
