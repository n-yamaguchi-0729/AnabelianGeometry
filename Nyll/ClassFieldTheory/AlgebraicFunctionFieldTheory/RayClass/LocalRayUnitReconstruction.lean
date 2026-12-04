/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Basic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteFiniteQuotients
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Original boundary unit maps from their actual Artin images

Once the same ray comparison preserves the ordinary unit images, the existing
local Artin embeddings give a unique equivalence of the original ordinary-unit
classes in the local ray factors. The construction restricts to those subgroups
from the start. The positive
component away from each specified place is the existing embedding criterion.

The marked geometric inertia comparison must supply the image equality in its
later consumer. This lemma constructs the local unit equivalence from that
equality; it does not assume a local unit map or a global multiplicative map.
-/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

universe u₁ v₁ u₂ v₂

variable {k₁ : Type u₁} {K₁ : Type v₁} {k₂ : Type u₂} {K₂ : Type v₂}
    [Field k₁] [Finite k₁] [Field K₁] [Algebra k₁ K₁]
    [Algebra (RatFunc k₁) K₁] [IsScalarTower k₁ (RatFunc k₁) K₁]
    [FunctionField k₁ K₁] [HasPrincipalDivisors k₁ K₁]
    [Field k₂] [Finite k₂] [Field K₂] [Algebra k₂ K₂]
    [Algebra (RatFunc k₂) K₂] [IsScalarTower k₂ (RatFunc k₂) K₂]
    [FunctionField k₂ K₂] [HasPrincipalDivisors k₂ K₂]

/-- The original Artin unit images determine a unique equivalence of the
same ordinary-unit subgroups of the local ray factors, commuting with their
original Artin symbols. -/
theorem existsUnique_localRayUnitEquiv_of_image
    (m₁ : Modulus k₁ K₁) (v₁ : Place k₁ K₁)
    (m₂ : Modulus k₂ K₂) (v₂ : Place k₂ K₂)
    (e : (localAbsoluteAbelianProfinite K₁ ⧸ artinRaySubgroup m₁) ≃*
      (localAbsoluteAbelianProfinite K₂ ⧸ artinRaySubgroup m₂))
    (himage : ((localRayFactorUnits m₁ v₁).map (localRayAbsoluteArtin m₁ v₁)).map
        e.toMonoidHom = (localRayFactorUnits m₂ v₂).map (localRayAbsoluteArtin m₂ v₂))
    (hm₁ : ∃ w : Place k₁ K₁, w ≠ v₁ ∧ m₁ w ≠ 0)
    (hm₂ : ∃ w : Place k₂ K₂, w ≠ v₂ ∧ m₂ w ≠ 0) :
    ∃! φ : localRayFactorUnits m₁ v₁ ≃* localRayFactorUnits m₂ v₂,
      ∀ a, localRayAbsoluteArtin m₂ v₂ (φ a) = e (localRayAbsoluteArtin m₁ v₁ a) := by
  let U₁ := localRayFactorUnits m₁ v₁
  let U₂ := localRayFactorUnits m₂ v₂
  let f₁ := localRayAbsoluteArtin m₁ v₁
  let f₂ := localRayAbsoluteArtin m₂ v₂
  have hf₁ : Function.Injective f₁ := localRayAbsoluteArtin_injective m₁ v₁ hm₁
  have hf₂ : Function.Injective f₂ := localRayAbsoluteArtin_injective m₂ v₂ hm₂
  let E₁ : U₁ ≃* U₁.map f₁ := U₁.equivMapOfInjective f₁ hf₁
  let E₂ : U₂ ≃* U₂.map f₂ := U₂.equivMapOfInjective f₂ hf₂
  let T : U₁.map f₁ ≃* U₂.map f₂ :=
    (e.subgroupMap (U₁.map f₁)).trans (MulEquiv.subgroupCongr himage)
  let φ : U₁ ≃* U₂ := E₁.trans (T.trans E₂.symm)
  have hφ (a : U₁) : f₂ (φ a) = e (f₁ a) := by
    let y : U₂.map f₂ := T (E₁ a)
    have hleft : (E₂ (E₂.symm y) :
        localAbsoluteAbelianProfinite K₂ ⧸ artinRaySubgroup m₂) = f₂ (E₂.symm y) :=
      Subgroup.coe_equivMapOfInjective_apply U₂ f₂ hf₂ (E₂.symm y)
    have hmiddle := congrArg
      (fun z : U₂.map f₂ => (z : localAbsoluteAbelianProfinite K₂ ⧸ artinRaySubgroup m₂))
      (E₂.apply_symm_apply y)
    have hright : (y : localAbsoluteAbelianProfinite K₂ ⧸ artinRaySubgroup m₂) =
        e (f₁ a) := by
      have hcongr := MulEquiv.subgroupCongr_apply himage
        ((e.subgroupMap (U₁.map f₁)) (E₁ a))
      have hmap := MulEquiv.coe_subgroupMap_apply e (U₁.map f₁) (E₁ a)
      have hunit := Subgroup.coe_equivMapOfInjective_apply U₁ f₁ hf₁ a
      exact hcongr.trans (hmap.trans (congrArg e hunit))
    exact hleft.symm.trans (hmiddle.trans hright)
  refine ⟨φ, hφ, ?_⟩
  intro ψ hψ
  apply MulEquiv.ext
  intro a
  apply Subtype.ext
  apply hf₂
  exact (hψ a).trans (hφ a).symm

end FunctionField.RayClass
