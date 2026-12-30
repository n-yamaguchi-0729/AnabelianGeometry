/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionPointedConjugacy

/-! # Intrinsic geometric kernels of the actual selected arithmetic covers -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace ProCGroups

variable {P R Γ Γ' : Type*} [Group P] [TopologicalSpace P] [Group R] [TopologicalSpace R]
  [Group Γ] [Group Γ']

/-- A cover group's geometric kernel is the intersection with the original
geometric kernel, computed inside the specified arithmetic cover subgroup. -/
def arithmeticCoverKernelEquiv (p : P →* Γ) (q : R →* Γ')
    (U : Subgroup P) (e : R ≃ₜ* U)
    (h : ∀ g, q g = 1 ↔ p (e g).val = 1) : q.ker ≃ₜ* U.comap p.ker.subtype := by
  let B := U.comap p.ker.subtype
  let f : q.ker → B := fun g => ⟨⟨(e g.val).val, (h g.val).mp g.property⟩, (e g.val).property⟩
  let g : B → q.ker := fun v =>
    let z : U := ⟨v.val.val, v.property⟩
    ⟨e.symm z, (h (e.symm z)).mpr (by rw [e.apply_symm_apply]; exact v.val.property)⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := ?_
      map_mul' := ?_
      continuous_toFun := ((continuous_subtypeVal.comp (e.continuous.comp
        continuous_subtypeVal)).subtype_mk _).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).subtype_mk _ }
  · intro v
    let z : U := ⟨v.val.val, v.property⟩
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : U => a.val) (e.apply_symm_apply z)
  · intro a b
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : U => z.val) (map_mul e a.val b.val)

/-- The arithmetic cover kernel comparison uses the same element of the
original arithmetic group as the specified cover comparison. -/
theorem arithmeticCoverKernelEquiv_val (p : P →* Γ) (q : R →* Γ')
    (U : Subgroup P) (e : R ≃ₜ* U)
    (h : ∀ g, q g = 1 ↔ p (e g).val = 1) (g : q.ker) :
    (arithmeticCoverKernelEquiv p q U e h g).val.val = (e g.val).val := rfl

end ProCGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The actual arithmetic label over the finite stage has the same geometric
kernel as the original label restricted to the actual cover group. -/
theorem arithmeticCover_pointed_ker_iff
    (k E κ : Type u) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsSepClosure k κ] [IsSepClosure E κ] {X W : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) (d : W ⟶ Spec (.of E)) (a : W ⟶ X)
    (ha : a ≫ c = d ≫ Spec.algebraMap k E)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ W) (x : Spec (.of Ω) ⟶ X) (hx : y ≫ a = x)
    (g : π₁ᵉᵗ(y)) : arithmeticFundamentalGroupHom E κ d y g = 1 ↔
      arithmeticFundamentalGroupHom k κ c x (pointedFundamentalGroupHom a y x hx g) = 1 := by
  obtain ⟨α, hα⟩ := arithmeticFundamentalGroupHom_fieldExtension_pointed_conjugate
    k E κ c d a ha y x hx
  have hinj : Function.Injective (fun b : Gal(κ/E) => b.restrictScalars k) := by
    intro b b' hb
    ext z
    exact congrArg (fun e : Gal(κ/k) => e z) hb
  have hαg := hα g
  constructor
  · intro h
    rw [h] at hαg
    have hv : α * arithmeticFundamentalGroupHom k κ c x
        (pointedFundamentalGroupHom a y x hx g) * α⁻¹ = 1 := hαg.symm
    have he := congrArg (fun b : Gal(κ/k) => α⁻¹ * b * α) hv
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, mul_one, inv_mul_cancel]
      using he
  · intro h
    rw [h, mul_one, mul_inv_cancel] at hαg
    exact hinj hαg

end AlgebraicGeometry.FiniteEtale
