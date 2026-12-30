/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.MarkedMultiplicationGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPrimaryTateLinear

/-! # Galois action on the actual prime-power multiplication coordinates -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
  [IsSepClosure F K] [IsSepClosed K]
  {X : Scheme} {f : X ⟶ Spec (.of F)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw F f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "bmap" => Spec.algebraMap F K
local notation "Gη" => RelativeGroupLaw.baseChange (Spec.algebraMap F K) G
local notation "hcη" => IsCommutative.baseChange (Spec.algebraMap F K) hc
local notation "unitF" => Subtype.val (RelativeGroupLaw.one G (𝟙 (Spec (CommRingCat.of F))))
local notation "unitK" => Subtype.val (RelativeGroupLaw.one Gη (𝟙 (Spec (CommRingCat.of K))))

attribute [local instance] properGeometricProjection smoothGeometricProjection

/-- Rational-unit conjugation acts on every coordinate of the actual
prime-power Tate monodromy by the original coefficient automorphism. -/
theorem originalPrimePowerTateHom_rationalUnit_conjugate
    (σ : Gal(K/F)) (a b : π₁ᵉᵗ(unitK))
    (h : unitGeomToBase G b = fieldSourceAbsoluteGaloisHom F K unitF σ *
      unitGeomToBase G a * (fieldSourceAbsoluteGaloisHom F K unitF σ)⁻¹) :
    (originalPrimePowerTateHom G hc p b).toAdd =
      TateModule.map p (AlgPoints.map σ.toAlgHom) (originalPrimePowerTateHom G hc p a).toAdd := by
  apply Subtype.ext
  funext m
  let M := G.AlgPoints hc K
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  let n : ℕ+ := ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m⟩
  let j : unitIndices F := ⟨n, unitIndex_charZero n⟩
  let jK : unitIndices K := ⟨n, unitIndex_charZero n⟩
  have hcoord (c : π₁ᵉᵗ(unitK)) :
      TateModule.proj p M m (originalPrimePowerTateHom G hc p c).toAdd =
        E (monodromy Gη hcη jK c).val := by
    rw [originalPrimePowerTateHom_apply, genericPrimePowerMonodromy_coordinate]
    rfl
  have heval : E (monodromy Gη hcη jK b).val =
      AlgPoints.map σ.toAlgHom (E (monodromy Gη hcη jK a).val) :=
    multiplicationMonodromy_rationalUnit_conjugate G hc j σ a b h
  change TateModule.proj p M m (originalPrimePowerTateHom G hc p b).toAdd =
    AlgPoints.map σ.toAlgHom (TateModule.proj p M m (originalPrimePowerTateHom G hc p a).toAdd)
  rw [hcoord b, hcoord a]
  exact heval

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
