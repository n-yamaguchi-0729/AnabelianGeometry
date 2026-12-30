/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Transport of marked cusp comparisons along the two chart isomorphisms -/

@[expose] public section

noncomputable section

open ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms.OverQuotientEquiv

variable {P Q P' Q' Γ : Type*} [Group P] [Group Q] [Group P'] [Group Q'] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace P'] [TopologicalSpace Q']
  {p : P →* Γ} {q : Q →* Γ} {p' : P' →* Γ} {q' : Q' →* Γ}

/-- A cusp decomposition comparison is transported to its actual chart
images, with the original target conjugator transported by the same map. -/
theorem transport_cusp_map
    (f : OverQuotientEquiv p p') (g : OverQuotientEquiv q q')
    (β : OverQuotientEquiv p q)
    (D : Subgroup P) (E : Subgroup Q) (c : Q)
    (h : D.map β.val.toMonoidHom = E.map (MulAut.conj c).toMonoidHom) :
    let β' := (f.symm.trans β).trans g
    (D.map f.val.toMonoidHom).map β'.val.toMonoidHom =
      (E.map g.val.toMonoidHom).map (MulAut.conj (g.val c)).toMonoidHom := by
  intro β'
  have hf : β'.val.toMonoidHom.comp f.val.toMonoidHom =
      g.val.toMonoidHom.comp β.val.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change g.val (β.val (f.val.symm (f.val x))) = g.val (β.val x)
    rw [f.val.symm_apply_apply]
  have hg : g.val.toMonoidHom.comp (MulAut.conj c).toMonoidHom =
      (MulAut.conj (g.val c)).toMonoidHom.comp g.val.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change g.val (c * x * c⁻¹) = g.val c * g.val x * (g.val c)⁻¹
    rw [map_mul, map_mul, map_inv]
  rw [Subgroup.map_map, hf, ← Subgroup.map_map, h, Subgroup.map_map, hg,
    ← Subgroup.map_map]

/-- The transported decomposition comparison also works with the actual
chart primes specified up to conjugacy. -/
theorem transport_cusp_conjugacy
    (f : OverQuotientEquiv p p') (g : OverQuotientEquiv q q')
    (β : OverQuotientEquiv p q)
    (D : Subgroup P) (E : Subgroup Q) (D' : Subgroup P') (E' : Subgroup Q')
    (c : Q) (a : P') (b : Q')
    (h : D.map β.val.toMonoidHom = E.map (MulAut.conj c).toMonoidHom)
    (hf : D.map f.val.toMonoidHom = D'.map (MulAut.conj a).toMonoidHom)
    (hg : E.map g.val.toMonoidHom = E'.map (MulAut.conj b).toMonoidHom) :
    let β' := (f.symm.trans β).trans g
    D'.map β'.val.toMonoidHom =
      E'.map (MulAut.conj ((β'.val a)⁻¹ * g.val c * b)).toMonoidHom := by
  intro β'
  let M := β'.val
  let L := (MulAut.conj (M a)⁻¹).toMonoidHom
  have hmaps := transport_cusp_map f g β D E c h
  change (D.map f.val.toMonoidHom).map M.toMonoidHom =
    (E.map g.val.toMonoidHom).map (MulAut.conj (g.val c)).toMonoidHom at hmaps
  rw [hf, hg] at hmaps
  have H := congrArg (fun K : Subgroup Q' => K.map L) hmaps
  simp only [Subgroup.map_map] at H
  have hleft : L.comp (M.toMonoidHom.comp (MulAut.conj a).toMonoidHom) = M.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change (M a)⁻¹ * M (a * x * a⁻¹) * ((M a)⁻¹)⁻¹ = M x
    simp only [map_mul, map_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one,
      inv_mul_cancel_left]
  have hright : L.comp ((MulAut.conj (g.val c)).toMonoidHom.comp
      (MulAut.conj b).toMonoidHom) =
    (MulAut.conj ((M a)⁻¹ * g.val c * b)).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change (M a)⁻¹ * (g.val c * (b * x * b⁻¹) * (g.val c)⁻¹) * ((M a)⁻¹)⁻¹ =
      ((M a)⁻¹ * g.val c * b) * x * ((M a)⁻¹ * g.val c * b)⁻¹
    simp only [mul_inv_rev, mul_assoc]
  rw [hleft, hright] at H
  exact H

/-- The induced geometric kernel map at the two charts is the original
kernel map transported through the marked chart isomorphisms. -/
theorem transport_kernel_apply
    (f : OverQuotientEquiv p p') (g : OverQuotientEquiv q q')
    (β : OverQuotientEquiv p q) (x : p.ker) :
    let β' := (f.symm.trans β).trans g
    kernelContinuousMulEquiv β'.val p' q' β'.property
        (kernelContinuousMulEquiv f.val p p' f.property x) =
      kernelContinuousMulEquiv g.val q q' g.property
        (kernelContinuousMulEquiv β.val p q β.property x) := by
  intro β'
  apply Subtype.ext
  change g.val (β.val (f.val.symm (f.val x.val))) = g.val (β.val x.val)
  rw [f.val.symm_apply_apply]

/-- A geometric comparison on the original kernel representatives gives the
same comparison on their chart primary classes. -/
theorem transport_primary_apply
    {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    (f : OverQuotientEquiv p p') (g : OverQuotientEquiv q q')
    (β : OverQuotientEquiv p q) (E₁ : A ≃ₜ* p'.ker) (E₂ : B ≃ₜ* q'.ker)
    (x : p.ker) (y : q.ker) (a : A) (b : B)
    (ha : E₁ a = kernelContinuousMulEquiv f.val p p' f.property x)
    (hb : E₂ b = kernelContinuousMulEquiv g.val q q' g.property y)
    (h : kernelContinuousMulEquiv β.val p q β.property x = y) :
    let β' := (f.symm.trans β).trans g
    ((E₁.trans (kernelContinuousMulEquiv β'.val p' q' β'.property)).trans E₂.symm) a = b := by
  intro β'
  apply E₂.injective
  change E₂ (E₂.symm (kernelContinuousMulEquiv β'.val p' q' β'.property (E₁ a))) = E₂ b
  rw [E₂.apply_symm_apply, ha]
  exact (transport_kernel_apply f g β x).trans
    ((congrArg (kernelContinuousMulEquiv g.val q q' g.property) h).trans hb.symm)

end AnabelianGeometry.ArithmeticIsomorphisms.OverQuotientEquiv
