/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.GeometricOuterOfSchemeIso
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepMixedRepresentatives

/-! # The mixed comparison of actual geometric three-step outer classes -/

@[expose] public section

noncomputable section

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

universe u v

section
variable {P Q : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (sigma : Set ℕ) (p : P →ₜ* Γ) (q : Q →ₜ* Γ)

namespace ProCGroups.Abelian.MixedAbelianProSigma

/-- The induced mixed map follows any actual matching of three-step representatives. -/
theorem mixedEquivOfThreeStep_apply_mk_of_eq
    (a : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
    (ha : ∀ z, arithmeticThreeStepProjection q (a z) = arithmeticThreeStepProjection p z)
    (x : P) (y : Q)
    (h : a (arithmeticThreeStepMk p.ker x) = arithmeticThreeStepMk q.ker y) :
    mixedEquivOfThreeStep sigma p q a ha (arithmeticMk sigma p.ker x) =
      arithmeticMk sigma q.ker y := by
  let C := arithmeticThreeStepMixedEquiv sigma q
  apply C.injective
  change C (C.symm _) = _
  rw [C.apply_symm_apply]
  change arithmeticMk sigma (arithmeticThreeStepProjection q).ker
    (a (arithmeticThreeStepMk p.ker x)) =
      arithmeticMk sigma (arithmeticThreeStepProjection q).ker (arithmeticThreeStepMk q.ker y)
  exact congrArg (arithmeticMk sigma (arithmeticThreeStepProjection q).ker) h

end ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The comparison from the actual arithmetic three-step quotient to the mixed quotient. -/
def OverQuotientEquiv.mixedOfThreeStep
    (e : OverQuotientEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom) :
    OverQuotientEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom :=
  ⟨mixedEquivOfThreeStep sigma p q e.val e.property,
    mixedEquivOfThreeStep_over_base sigma p q e.val e.property⟩

/-- Reduction to the mixed quotient sends geometric conjugacy to geometric conjugacy. -/
theorem GeometricInnerRelated.mixedOfThreeStep
    {e f : OverQuotientEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom} (h : GeometricInnerRelated e f) :
    GeometricInnerRelated (e.mixedOfThreeStep sigma p q) (f.mixedOfThreeStep sigma p q) := by
  obtain ⟨a, ha, h⟩ := h
  let p₃ := arithmeticThreeStepMk p.ker
  let q₃ := arithmeticThreeStepMk q.ker
  let m := arithmeticMk sigma q.ker
  obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective (arithmeticThirdDerived q.ker) a
  have hc' : q₃ c = a := hc
  have hmark : arithmeticProjection sigma q (m c) = 1 := by
    change q c = 1
    change arithmeticThreeStepProjection q (q₃ c) = 1
    rw [hc']
    exact ha
  refine ⟨m c, hmark, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma p.ker) z
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (arithmeticThirdDerived q.ker) (e.val (p₃ x))
  have hy' : e.val (p₃ x) = q₃ y := hy.symm
  have hf' : f.val (p₃ x) = q₃ (c * y * c⁻¹) := by
    rw [h, hy', map_mul, map_mul, map_inv, hc']
  change mixedEquivOfThreeStep sigma p q f.val f.property (arithmeticMk sigma p.ker x) =
    m c * mixedEquivOfThreeStep sigma p q e.val e.property (arithmeticMk sigma p.ker x) * (m c)⁻¹
  rw [mixedEquivOfThreeStep_apply_mk_of_eq sigma p q f.val f.property x (c * y * c⁻¹) hf',
    mixedEquivOfThreeStep_apply_mk_of_eq sigma p q e.val e.property x y hy',
    map_mul, map_mul, map_inv]

/-- Canonical reduction of three-step outer classes over the original arithmetic group. -/
def OuterEquiv.mixedOfThreeStep :
    OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom →
    OuterEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom :=
  Quotient.map (OverQuotientEquiv.mixedOfThreeStep sigma p q)
    (fun _ _ h => GeometricInnerRelated.mixedOfThreeStep sigma p q h)

end AnabelianGeometry.ArithmeticIsomorphisms
end
