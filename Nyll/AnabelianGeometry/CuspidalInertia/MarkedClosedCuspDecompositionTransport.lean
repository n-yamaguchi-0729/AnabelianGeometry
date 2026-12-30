/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # A common geometric conjugation transports the original decomposition -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

open ProCGroups

variable {G₁ G₂ A₁ A₂ Γ : Type*}
  [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  [Group A₁] [TopologicalSpace A₁] [Group A₂] [TopologicalSpace A₂] [Group Γ]
  (q₁ : A₁ →* Γ) (q₂ : A₂ →* Γ) (Φ : A₁ ≃ₜ* A₂)
  (hΦ : ∀ a, q₂ (Φ a) = q₁ a)
  (E₁ : G₁ ≃ₜ* q₁.ker) (E₂ : G₂ ≃ₜ* q₂.ker)

/-- The corrected marked isomorphism on the original arithmetic group
restricts to its corrected geometric kernel isomorphism. -/
theorem markedKernel_conj_intertwines (a : G₂) (x : G₁) :
    let e := (E₁.trans (kernelContinuousMulEquiv Φ q₁ q₂ hΦ)).trans E₂.symm
    let ι₁ := q₁.ker.subtype.comp E₁.toMonoidHom
    let ι₂ := q₂.ker.subtype.comp E₂.toMonoidHom
    MulAut.conj (ι₂ a) (Φ (ι₁ x)) = ι₂ (MulAut.conj a (e x)) := by
  intro e ι₁ ι₂
  let h := kernelContinuousMulEquiv Φ q₁ q₂ hΦ
  have hk : ι₂ (e x) = Φ (ι₁ x) :=
    (congrArg Subtype.val (E₂.apply_symm_apply (h (E₁ x)))).trans
      (kernelContinuousMulEquiv_coe_apply Φ q₁ q₂ hΦ (E₁ x))
  change ι₂ a * Φ (ι₁ x) * (ι₂ a)⁻¹ = ι₂ (a * e x * a⁻¹)
  rw [map_mul, map_mul, map_inv, hk]

/-- The same conjugating element that matches the geometric inertia groups
transports both arithmetic inertia and actual closed-cusp decompositions.
The decomposition equalities are furnished by the native closed-cusp
normalizer theorem. -/
theorem markedKernel_closedCusp_decomposition_transport
    (J₁ : Subgroup G₁) (J₂ : Subgroup G₂) (D₁ : Subgroup A₁) (D₂ : Subgroup A₂) (a : G₂) :
    let e := (E₁.trans (kernelContinuousMulEquiv Φ q₁ q₂ hΦ)).trans E₂.symm
    let ι₁ := q₁.ker.subtype.comp E₁.toMonoidHom
    let ι₂ := q₂.ker.subtype.comp E₂.toMonoidHom
    D₁ = Subgroup.normalizer (J₁.map ι₁).carrier →
    D₂ = Subgroup.normalizer (J₂.map ι₂).carrier →
    ((J₁.map e.toMonoidHom).map (MulAut.conj a).toMonoidHom = J₂) →
    (((J₁.map ι₁).map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = J₂.map ι₂) ∧
      ((D₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = D₂) := by
  intro e ι₁ ι₂ hD₁ hD₂ hI
  let f := Φ.toMulEquiv.trans (MulAut.conj (ι₂ a))
  let g := e.toMulEquiv.trans (MulAut.conj a)
  have hcomm : f.toMonoidHom.comp ι₁ = ι₂.comp g.toMonoidHom :=
    MonoidHom.ext (markedKernel_conj_intertwines q₁ q₂ Φ hΦ E₁ E₂ a)
  have hg : J₁.map g.toMonoidHom = J₂ :=
    (Subgroup.map_map J₁ (MulAut.conj a).toMonoidHom e.toMonoidHom).symm.trans hI
  have hf : (J₁.map ι₁).map f.toMonoidHom = J₂.map ι₂ := by
    calc
      (J₁.map ι₁).map f.toMonoidHom = J₁.map (f.toMonoidHom.comp ι₁) :=
        Subgroup.map_map J₁ f.toMonoidHom ι₁
      _ = J₁.map (ι₂.comp g.toMonoidHom) := congrArg (fun m => J₁.map m) hcomm
      _ = (J₁.map g.toMonoidHom).map ι₂ := (Subgroup.map_map J₁ ι₂ g.toMonoidHom).symm
      _ = J₂.map ι₂ := congrArg (fun J => J.map ι₂) hg
  refine ⟨(Subgroup.map_map (J₁.map ι₁)
    (MulAut.conj (ι₂ a)).toMonoidHom Φ.toMonoidHom).trans hf, ?_⟩
  calc
    (D₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = D₁.map f.toMonoidHom :=
      Subgroup.map_map D₁ (MulAut.conj (ι₂ a)).toMonoidHom Φ.toMonoidHom
    _ = (Subgroup.normalizer (J₁.map ι₁).carrier).map f.toMonoidHom :=
      congrArg (fun D => D.map f.toMonoidHom) hD₁
    _ = Subgroup.normalizer ((J₁.map ι₁).map f.toMonoidHom).carrier :=
      Subgroup.map_normalizer_eq_of_bijective (J₁.map ι₁) f.bijective
    _ = Subgroup.normalizer (J₂.map ι₂).carrier :=
      congrArg (fun I => Subgroup.normalizer I.carrier) hf
    _ = D₂ := hD₂.symm

include hΦ in
/-- A conjugation by a geometric kernel element leaves the arithmetic
labels of a transported decomposition subgroup unchanged. -/
theorem marked_decomposition_labels_eq_of_geometric_conjugate
    (D₁ : Subgroup A₁) (D₂ : Subgroup A₂) (a : G₂) :
    let ι₂ := q₂.ker.subtype.comp E₂.toMonoidHom
    (D₁.map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = D₂ →
      D₁.map q₁ = D₂.map q₂ := by
  intro ι₂ hD
  let f := Φ.toMulEquiv.trans (MulAut.conj (ι₂ a))
  have ha : q₂ (ι₂ a) = 1 := (E₂ a).property
  have hf : q₂.comp f.toMonoidHom = q₁ := by
    apply MonoidHom.ext
    intro b
    change q₂ (ι₂ a * Φ b * (ι₂ a)⁻¹) = q₁ b
    rw [map_mul, map_mul, map_inv, ha, hΦ, one_mul, inv_one, mul_one]
  have hF : D₁.map f.toMonoidHom = D₂ :=
    (Subgroup.map_map D₁ (MulAut.conj (ι₂ a)).toMonoidHom Φ.toMonoidHom).symm.trans hD
  calc
    D₁.map q₁ = D₁.map (q₂.comp f.toMonoidHom) := congrArg (fun p => D₁.map p) hf.symm
    _ = (D₁.map f.toMonoidHom).map q₂ := (Subgroup.map_map D₁ q₂ f.toMonoidHom).symm
    _ = D₂.map q₂ := congrArg (fun D => D.map q₂) hF

end AnabelianGeometry.CuspidalInertia
