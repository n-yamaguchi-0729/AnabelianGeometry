module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameArithmeticFrobenius

/-!
# Primary tame characters of the geometric constant base change

This comparison uses the original pullback symmetry and the character
comparison of the tame arithmetic kernel.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open EtaleCohomology.Classical EtaleFundamentalGroups
open EtaleFundamentalGroups.Cohomology EtaleFundamentalGroups.Tame ProCGroups ProCGroups.Abelian
open TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

section TameFrobenius

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [ConnectedSpace ↑(pullback (Spec.algebraMap k κ) (j ≫ c))]
  (xi : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x₀" => xi ≫ pullback.snd b (j ≫ c)
local notation "πt" => tameArithmeticProjection k κ c j x₀

/-- Geometric cohomology in the coefficient-base-change presentation,
expressed as rationalized characters of the native tame arithmetic kernel. -/
noncomputable def geometricCharacterEquiv (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) :
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule p D
    rationalEllAdicCohomology p (pullback b (j ≫ c)) 1 ≃ₗ[ℚ_[p]]
      TensorProduct ℤ_[p] ℚ_[p] (Additive (D →ₜ* Multiplicative ℤ_[p])) := by
  intro D _moduleD
  let s := pullbackSymmetry b (j ≫ c)
  let hrev : ConnectedSpace ↑(pullback (j ≫ c) b) :=
    s.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let S := rationalEllAdicH1Iso xi p s
  exact S.symm.trans (tameArithmeticRationalCharacterEquiv k κ c j xi p hp)

/-- The comparison pulls back along the inverse of the original symmetry. -/
theorem geometricCharacterEquiv_apply
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k))
    (a : rationalEllAdicCohomology p (pullback b (j ≫ c)) 1) :
    let D := (πt).toMonoidHom.ker
    let _moduleD := padicCharacterModule p D
    let s := pullbackSymmetry b (j ≫ c)
    geometricCharacterEquiv k κ c j xi p hp a =
      tameArithmeticRationalCharacterEquiv k κ c j xi p hp
        (rationalEllAdicCohomologyPullback p s.inv 1 a) := rfl

end TameFrobenius

end AnabelianGeometry.WeightFiltration
