/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveMetabelianBoundaryParameter
public import Nyll.AnabelianGeometry.CuspidalInertia.MarkedClosedCuspDecompositionTransport
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-! # Recover geometric inertia subgroup transport from the marked parameters -/

public section

noncomputable section

open AnabelianGeometry.CuspidalInertia ProCGroups

namespace AnabelianGeometry.WeightFiltration

/-- An inverse geometric conjugator in the marked groups gives a conjugator
matching the original geometric inertia ranges. -/
theorem markedKernel_inertiaMap_of_parameter
    {P Q Γ G H R : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group Γ] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (p : P →* Γ) (q : Q →* Γ) (Φ : P ≃ₜ* Q) (hΦ : ∀ v, q (Φ v) = p v)
    (E₁ : G ≃ₜ* p.ker) (E₂ : H ≃ₜ* q.ker)
    (b : R → G) (c : R → H) (m : R ≃ R)
    (I : Subgroup G) (J : Subgroup H)
    (hb : ∀ x, x ∈ I ↔ ∃ r, b r = x) (hc : ∀ y, y ∈ J ↔ ∃ r, c r = y)
    (d : Q) (hd : q d = 1)
    (h : ∀ t, Φ (E₁ (b t)).val = d * (E₂ (c (m t))).val * d⁻¹) :
    let Ψ := (E₁.trans (kernelContinuousMulEquiv Φ p q hΦ)).trans E₂.symm
    ∃ a : H, ((I.map Ψ.toMonoidHom).map (MulAut.conj a).toMonoidHom) = J := by
  intro Ψ
  let a := E₂.symm (⟨d, hd⟩ : q.ker)⁻¹
  have ha : (E₂ a).val = d⁻¹ := congrArg Subtype.val (E₂.apply_symm_apply _)
  refine ⟨a, ?_⟩
  rw [Subgroup.map_map]
  change I.map ((Ψ.toMulEquiv.trans (MulAut.conj a)).toMonoidHom) = J
  apply subgroupMap_eq_of_inertiaParameter (Ψ.toMulEquiv.trans (MulAut.conj a)) b c m I J hb hc
  intro t
  apply E₂.injective
  apply Subtype.ext
  change (E₂ (MulAut.conj a (Ψ (b t)))).val = (E₂ (c (m t))).val
  refine (markedKernel_conj_intertwines p q Φ hΦ E₁ E₂ a (b t)).symm.trans ?_
  change MulAut.conj (E₂ a).val (Φ (E₁ (b t)).val) = (E₂ (c (m t))).val
  rw [MulAut.conj_apply, ha, h t]
  group

/-- Reparameterizing both inertia groups by the same primary roots coordinate
recovers their geometric conjugacy from a common p-adic unit. -/
theorem markedKernel_inertiaMap_of_padicParameter
    {P Q Γ G H R : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group Γ] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (p : P →* Γ) (q : Q →* Γ) (Φ : P ≃ₜ* Q) (hΦ : ∀ v, q (Φ v) = p v)
    (E₁ : G ≃ₜ* p.ker) (E₂ : H ≃ₜ* q.ker)
    (b : R → G) (c : R → H) (I : Subgroup G) (J : Subgroup H)
    (hb : ∀ x, x ∈ I ↔ ∃ r, b r = x) (hc : ∀ y, y ∈ J ↔ ∃ r, c r = y)
    (ell : ℕ) [Fact ell.Prime] (e : Multiplicative ℤ_[ell] ≃ R) (u : ℤ_[ell]ˣ)
    (d : Q) (hd : q d = 1) (h : ∀ t : ℤ_[ell],
      Φ (E₁ (b (e (Multiplicative.ofAdd t)))).val =
        d * (E₂ (c (e (Multiplicative.ofAdd (u.val * t))))).val * d⁻¹) :
    let Ψ := (E₁.trans (kernelContinuousMulEquiv Φ p q hΦ)).trans E₂.symm
    ∃ a : H, ((I.map Ψ.toMonoidHom).map (MulAut.conj a).toMonoidHom) = J := by
  let scale : Multiplicative ℤ_[ell] ≃ Multiplicative ℤ_[ell] :=
    { toFun := fun t => Multiplicative.ofAdd (u.val * t.toAdd)
      invFun := fun t => Multiplicative.ofAdd (u⁻¹.val * t.toAdd)
      left_inv := fun t => by
        apply Multiplicative.ext
        change u⁻¹.val * (u.val * t.toAdd) = t.toAdd
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun t => by
        apply Multiplicative.ext
        change u.val * (u⁻¹.val * t.toAdd) = t.toAdd
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  let m := e.symm.trans (scale.trans e)
  apply markedKernel_inertiaMap_of_parameter p q Φ hΦ E₁ E₂ b c m I J hb hc d hd
  intro r
  obtain ⟨t, rfl⟩ := e.surjective r
  have hm : m (e t) = e (Multiplicative.ofAdd (u.val * t.toAdd)) := by
    change e (scale (e.symm (e t))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [hm]
  exact h t.toAdd

/-- Conjugating either chosen geometric inertia subgroup does not alter the
boundary correspondence. The new matching conjugator is explicit. -/
theorem subgroup_map_match_of_conjugates
    {G K : Type*} [Group G] [Group K] (f : G →* K)
    (I : Subgroup G) (J : Subgroup K) (d : K) (a : G) (b : K)
    (h : (I.map f).map (MulAut.conj d).toMonoidHom = J) :
    (((I.map (MulAut.conj a).toMonoidHom).map f).map
        (MulAut.conj (b * d * (f a)⁻¹)).toMonoidHom) =
      J.map (MulAut.conj b).toMonoidHom := by
  rw [← h]
  simp only [Subgroup.map_map]
  apply congrArg (fun m => I.map m)
  apply MonoidHom.ext
  intro x
  change (b * d * (f a)⁻¹) * f (a * x * a⁻¹) * (b * d * (f a)⁻¹)⁻¹ =
    b * (d * f x * d⁻¹) * b⁻¹
  rw [map_mul, map_mul, map_inv]
  group

end AnabelianGeometry.WeightFiltration
