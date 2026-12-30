module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicDeckPlaceValue

/-! # Root-label equivariance of the original cyclic place correspondence -/

public section

noncomputable section

open AlgebraicCurve

namespace AnabelianGeometry.KummerTheory

private theorem rootLabel_of_deck
    {k F L : Type} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsGalois F L]
    {v : Place k F} {n : ℕ} {b : k} (z : L)
    (e : {r : k // r ^ n = b} ≃ Place.galoisPlaceFiber (L := L) v)
    (hv : ∀ r, (e r).val.HasValue z r.val)
    (δ : Gal(L/F)) (c : kˣ) (hc : δ z = algebraMap k L (c : k) * z)
    (r : {r : k // r ^ n = b}) :
    (e.symm (δ • e r)).val = (c : k)⁻¹ * r.val := by
  have h := hv (e.symm (δ • e r))
  rw [e.apply_symm_apply] at h
  exact h.unique (cyclicDeck_hasValue_smul δ (e r).val z r.val c (hv r) hc)

/-- On two original extending-place fibers, a comparison intertwining the
native deck action induces the power rule on their literal finite root labels. -/
theorem cyclicRootLabels_transport_of_deck
    {k F₁ F₂ L₁ L₂ : Type} [Field k] [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Algebra k F₁] [Algebra k F₂] [Algebra k L₁] [Algebra k L₂] [Algebra F₁ L₁] [Algebra F₂ L₂]
    [IsScalarTower k F₁ L₁] [IsScalarTower k F₂ L₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂] [IsGalois F₁ L₁] [IsGalois F₂ L₂]
    {v₁ : Place k F₁} {v₂ : Place k F₂} {n : ℕ} {b₁ b₂ : k} (z₁ : L₁) (z₂ : L₂)
    (e₁ : {r : k // r ^ n = b₁} ≃ Place.galoisPlaceFiber (L := L₁) v₁)
    (e₂ : {r : k // r ^ n = b₂} ≃ Place.galoisPlaceFiber (L := L₂) v₂)
    (hv₁ : ∀ r, (e₁ r).val.HasValue z₁ r.val) (hv₂ : ∀ r, (e₂ r).val.HasValue z₂ r.val)
    (d₁ : Gal(L₁/F₁) ≃* rootsOfUnity n k) (d₂ : Gal(L₂/F₂) ≃* rootsOfUnity n k)
    (hd₁ : ∀ δ, δ z₁ = algebraMap k L₁ (d₁ δ).val * z₁)
    (hd₂ : ∀ δ, δ z₂ = algebraMap k L₂ (d₂ δ).val * z₂)
    (μ : Gal(L₁/F₁) ≃* Gal(L₂/F₂)) (u : ℕ) (hu : ∀ δ, d₂ (μ δ) = d₁ δ ^ u)
    (t : Place.galoisPlaceFiber (L := L₁) v₁ ≃ Place.galoisPlaceFiber (L := L₂) v₂)
    (ht : ∀ δ w, t (δ • w) = μ δ • t w) :
    let h := (e₁.trans t).trans e₂.symm
    ∀ (ζ : rootsOfUnity n k) (r : {r : k // r ^ n = b₁})
      (hr : ((ζ.val : k) * r.val) ^ n = b₁),
      (h ⟨(ζ.val : k) * r.val, hr⟩).val = (ζ.val : k) ^ u * (h r).val := by
  intro h ζ r hr
  let δ := d₁.symm ζ⁻¹
  have hδ : d₁ δ = ζ⁻¹ := d₁.apply_symm_apply _
  have hδinv : (d₁ δ)⁻¹ = ζ := by rw [hδ, inv_inv]
  have hμinv : (d₂ (μ δ))⁻¹ = ζ ^ u := by rw [hu, ← inv_pow, hδinv]
  have hδval : ((d₁ δ).val : k)⁻¹ = (ζ.val : k) := by
    simpa only [Subgroup.coe_inv, Units.val_inv_eq_inv_val] using
      congrArg (fun a : rootsOfUnity n k => (a.val : k)) hδinv
  have hμval : ((d₂ (μ δ)).val : k)⁻¹ = (ζ.val : k) ^ u := by
    simpa only [Subgroup.coe_inv, Units.val_inv_eq_inv_val, Subgroup.coe_pow,
      Units.val_pow_eq_pow_val] using
      congrArg (fun a : rootsOfUnity n k => (a.val : k)) hμinv
  have h₁ := rootLabel_of_deck z₁ e₁ hv₁ δ (d₁ δ).val (hd₁ δ) r
  rw [hδval] at h₁
  have hroot : e₁.symm (δ • e₁ r) = ⟨(ζ.val : k) * r.val, hr⟩ := Subtype.ext h₁
  have hpoint : e₁ ⟨(ζ.val : k) * r.val, hr⟩ = δ • e₁ r := by
    rw [← hroot, e₁.apply_symm_apply]
  have h₂ := rootLabel_of_deck z₂ e₂ hv₂ (μ δ) (d₂ (μ δ)).val (hd₂ (μ δ)) (h r)
  change (e₂.symm (t (e₁ ⟨(ζ.val : k) * r.val, hr⟩))).val = _
  rw [hpoint, ht]
  have he₂ : e₂ (h r) = t (e₁ r) := e₂.apply_symm_apply _
  rw [hμval, he₂] at h₂
  exact h₂

end AnabelianGeometry.KummerTheory
