module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedModelPreimageTransport

/-! # Primary parameter reflection through the actual corrected preimages -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- In the primary geometric group the actual comparison correction acts
only by the action of its arithmetic label on the given parameter. -/
theorem markedModelPreimage_primary_parameter_of_correction
    {P A Γ Δ Z : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group A] [TopologicalSpace A] [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (a : A →* Δ) (H : Subgroup Γ) (i : Δ →* Γ)
    (hi : Function.Injective i) (S : MarkedModelPreimage p a H i)
    (f : Z → a.ker) (g : Z → p.toMonoidHom.ker) (w : Z → Z)
    (c : P) (d : A) (hc : p c = i (a d))
    (hmk : ∀ z, (S.equiv (f z).val).val = c * (g z).val * c⁻¹)
    (hconj : ∀ z, d * (f z).val * d⁻¹ = (f (w z)).val)
    (z : Z) :
    TopologicalAbelianization.mk _ (S.geometricKernelEquiv p a H i hi (f z)) =
      TopologicalAbelianization.mk _ (g (w z)) := by
  let E := (H.comap p.toMonoidHom).subtype.comp S.equiv.toMonoidHom
  let e := E d
  have hl : p e = p c := (S.label d).trans hc.symm
  let b : p.toMonoidHom.ker := ⟨e⁻¹ * c, by
    change p (e⁻¹ * c) = 1
    rw [map_mul, map_inv, hl, inv_mul_cancel]⟩
  have hact : e * E (f z).val * e⁻¹ = E (f (w z)).val := by
    simpa only [map_mul, map_inv] using congrArg E (hconj z)
  have hmk' : E (f (w z)).val = c * (g (w z)).val * c⁻¹ := hmk (w z)
  have hgeom : S.geometricKernelEquiv p a H i hi (f z) = b * g (w z) * b⁻¹ := by
    apply Subtype.ext
    change E (f z).val = (e⁻¹ * c) * (g (w z)).val * (e⁻¹ * c)⁻¹
    calc
      E (f z).val = e⁻¹ * (e * E (f z).val * e⁻¹) * e := by group
      _ = e⁻¹ * E (f (w z)).val * e := congrArg (fun v => e⁻¹ * v * e) hact
      _ = e⁻¹ * (c * (g (w z)).val * c⁻¹) * e := congrArg (fun v => e⁻¹ * v * e) hmk'
      _ = (e⁻¹ * c) * (g (w z)).val * (e⁻¹ * c)⁻¹ := by group
  rw [hgeom, map_mul, map_mul, map_inv,
    mul_comm (TopologicalAbelianization.mk _ b) (TopologicalAbelianization.mk _ (g (w z))),
    mul_inv_cancel_right]

/-- A primary equality at the two finite model representatives gives the
primary equality at the corresponding specified original elements. -/
theorem markedModelPreimage_reflect_primary_at
    {P Q A B Γ Δ : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Δ) (b : B →* Δ) (i : Δ →* Γ) (hi : Function.Injective i)
    (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)
    (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    let α := kernelContinuousMulEquiv Φ.val p.toMonoidHom q.toMonoidHom Φ.property
    let β := Φ.transportThroughMarkedModels p q H a b i hi S T
    let βK := kernelContinuousMulEquiv β.val a b β.property
    let SK := S.geometricKernelEquiv p a H i hi
    let TK := T.geometricKernelEquiv q b H i hi
    ∀ (x : p.toMonoidHom.ker) (y : q.toMonoidHom.ker) (x' : a.ker) (y' : b.ker),
      TopologicalAbelianization.mk _ (SK x') = TopologicalAbelianization.mk _ x →
      TopologicalAbelianization.mk _ (TK y') = TopologicalAbelianization.mk _ y →
      TopologicalAbelianization.mk _ (βK x') = TopologicalAbelianization.mk _ y' →
      TopologicalAbelianization.mk _ (α x) = TopologicalAbelianization.mk _ y := by
  intro α β βK SK TK x y x' y' hx hy hβ
  have hSquare : TK (βK x') = α (SK x') :=
    OverQuotientEquiv.transportThroughMarkedModels_geometricKernel_square p q H a b i hi S T Φ x'
  have hSource : TopologicalAbelianization.mk _ (α (SK x')) =
      TopologicalAbelianization.mk _ (α x) := by
    exact (TopologicalAbelianization.congr_apply_mk α (SK x')).symm.trans
      ((congrArg (TopologicalAbelianization.congr α) hx).trans
        (TopologicalAbelianization.congr_apply_mk α x))
  have hTarget : TopologicalAbelianization.mk _ (TK (βK x')) =
      TopologicalAbelianization.mk _ (TK y') := by
    exact (TopologicalAbelianization.congr_apply_mk TK (βK x')).symm.trans
      ((congrArg (TopologicalAbelianization.congr TK) hβ).trans
        (TopologicalAbelianization.congr_apply_mk TK y'))
  exact hSource.symm.trans ((congrArg (TopologicalAbelianization.mk _) hSquare.symm).trans
    (hTarget.trans hy))

/-- Transporting primary parameters through two corrected inclusions
returns the original parameter whenever the reindexings agree along the
model comparison. -/
theorem markedModelPreimage_reflect_primary_parameter
    {P Q A B Γ Δ Z : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group Γ] [TopologicalSpace Γ] [Group Δ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Δ) (b : B →* Δ) (i : Δ →* Γ) (hi : Function.Injective i)
    (S : MarkedModelPreimage p a H i) (T : MarkedModelPreimage q b H i)
    (Φ : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (f : Z → a.ker) (g : Z → b.ker)
    (f₀ : Z → p.toMonoidHom.ker) (g₀ : Z → q.toMonoidHom.ker)
    (r s u : Z → Z) (hr : Function.Surjective r) (hu : ∀ z, s (u z) = r z)
    (c₁ : P) (c₂ : Q) (d₁ : A) (d₂ : B)
    (hc₁ : p c₁ = i (a d₁)) (hc₂ : q c₂ = i (b d₂))
    (hmk₁ : ∀ z, (S.equiv (f z).val).val = c₁ * (f₀ z).val * c₁⁻¹)
    (hmk₂ : ∀ z, (T.equiv (g z).val).val = c₂ * (g₀ z).val * c₂⁻¹)
    (hd₁ : ∀ z, d₁ * (f z).val * d₁⁻¹ = (f (r z)).val)
    (hd₂ : ∀ z, d₂ * (g z).val * d₂⁻¹ = (g (s z)).val) :
    let α := kernelContinuousMulEquiv Φ.val p.toMonoidHom q.toMonoidHom Φ.property
    let β := Φ.transportThroughMarkedModels p q H a b i hi S T
    let βK := kernelContinuousMulEquiv β.val a b β.property
    (∀ z, TopologicalAbelianization.mk _ (βK (f z)) =
      TopologicalAbelianization.mk _ (g (u z))) →
    ∀ z, TopologicalAbelianization.mk _ (α (f₀ z)) = TopologicalAbelianization.mk _ (g₀ z) := by
  intro α β βK h z
  obtain ⟨w, rfl⟩ := hr z
  have hx := markedModelPreimage_primary_parameter_of_correction
    p a H i hi S f f₀ r c₁ d₁ hc₁ hmk₁ hd₁ w
  have hy := markedModelPreimage_primary_parameter_of_correction
    q b H i hi T g g₀ s c₂ d₂ hc₂ hmk₂ hd₂ (u w)
  exact markedModelPreimage_reflect_primary_at p q H a b i hi S T Φ
    (f₀ (r w)) (g₀ (r w)) (f w) (g (u w)) hx (hy.trans
      (congrArg (fun w₀ => TopologicalAbelianization.mk _ (g₀ w₀)) (hu w))) (h w)

end AnabelianGeometry.WeightFiltration
