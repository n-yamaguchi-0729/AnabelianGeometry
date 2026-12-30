/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPrimaryTateLinear

/-! # Kernel of Tate monodromy on the original generic points -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open GoodReductionJacobian ProCGroups

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

attribute [local instance] instIsProperBaseChangeStrAlgebraMap instSmoothBaseChangeStrAlgebraMap

variable {R Ω : Type} [CommRing R] [Field Ω] [CharZero Ω] [Algebra R Ω] [IsSepClosed Ω]
  {J : Scheme} {f : J ⟶ Spec (.of R)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

local notation "Gη" => RelativeGroupLaw.baseChange (Spec.algebraMap R Ω) G
local notation "hcη" => IsCommutative.baseChange (Spec.algebraMap R Ω) hc
local notation "xη" => Subtype.val (RelativeGroupLaw.one Gη (𝟙 (Spec (CommRingCat.of Ω))))

/-- Changing from the actual generic points to the original relative points
preserves the kernel of prime-power monodromy. -/
theorem originalPrimePowerTateHom_eq_one_iff_generic (γ : π₁ᵉᵗ(xη)) :
    originalPrimePowerTateHom G hc p γ = 1 ↔ toPrimePowerTateHom p Gη hcη γ = 1 := by
  let E := G.algPointsBaseChangeEquiv hc Gη hcη (fun _ _ _ => rfl)
  let T := TateModule.congr p E
  let η := toPrimePowerTateHom p Gη hcη γ
  change Multiplicative.ofAdd (T η.toAdd) = 1 ↔ η = 1
  constructor
  · intro h
    apply Multiplicative.toAdd.injective
    apply T.injective
    exact (congrArg Multiplicative.toAdd h).trans T.map_zero.symm
  · intro h
    rw [h]
    exact congrArg Multiplicative.ofAdd T.map_zero

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
