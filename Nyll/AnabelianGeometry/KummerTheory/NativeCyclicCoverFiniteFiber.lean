module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverPlaceCoordinates
public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverRootEquivariance
public import Nyll.AnabelianGeometry.KummerTheory.CyclicRootLabelCoefficientDescent

/-! # The actual native finite-place correspondence on rational root labels -/

public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

/-- Read the exact native place correspondence on the actual finite root
labels in the original constant field. The returned matching realizes the
same map on places and satisfies the root-of-unity deck equation there. -/
theorem exists_nativeCyclicCover_finiteRootLabels
    {k κ F₁ F₂ L₁ L₂ : Type} [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ L₁] [Algebra κ L₂] [Algebra F₁ L₁] [Algebra F₂ L₂]
    [IsScalarTower κ F₁ L₁] [IsScalarTower κ F₂ L₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂] [IsGalois F₁ L₁] [IsGalois F₂ L₂]
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (b₁ b₂ a₁ a₂ : k) (hr₁ : a₁ ^ (n : ℕ) = b₁) (hr₂ : a₂ ^ (n : ℕ) = b₂)
    (c₁ : RatFunc κ ≃ₐ[κ] F₁) (c₂ : RatFunc κ ≃ₐ[κ] F₂)
    (C₁ : RatFunc κ ≃ₐ[κ] L₁) (C₂ : RatFunc κ ≃ₐ[κ] L₂)
    (hC₁ : ∀ z, C₁.symm (algebraMap F₁ L₁ (c₁ z)) = ratFuncPowerHom κ n n.pos z)
    (hC₂ : ∀ z, C₂.symm (algebraMap F₂ L₂ (c₂ z)) = ratFuncPowerHom κ n n.pos z)
    (d₁ : Gal(L₁/F₁) ≃* rootsOfUnity (n : ℕ) κ)
    (d₂ : Gal(L₂/F₂) ≃* rootsOfUnity (n : ℕ) κ)
    (hd₁ : ∀ δ, δ (C₁ RatFunc.X) = algebraMap κ L₁ (d₁ δ).val * C₁ RatFunc.X)
    (hd₂ : ∀ δ, δ (C₂ RatFunc.X) = algebraMap κ L₂ (d₂ δ).val * C₂ RatFunc.X)
    (μ : Gal(L₁/F₁) ≃* Gal(L₂/F₂)) (u : ℕ) (hu : ∀ δ, d₂ (μ δ) = d₁ δ ^ u) :
    let v₁ := Place.congrEquiv c₁.toRingEquiv c₁.commutes (placeOfPoint κ (algebraMap k κ b₁))
    let v₂ := Place.congrEquiv c₂.toRingEquiv c₂.commutes (placeOfPoint κ (algebraMap k κ b₂))
    ∀ (t : Place.galoisPlaceFiber (L := L₁) v₁ ≃ Place.galoisPlaceFiber (L := L₂) v₂),
      (∀ δ w, t (δ • w) = μ δ • t w) →
      ∃ h : {r : k // r ^ (n : ℕ) = b₁} ≃ {r : k // r ^ (n : ℕ) = b₂},
        (∀ (r : {r : k // r ^ (n : ℕ) = b₁}) (z : Place.galoisPlaceFiber (L := L₁) v₁),
          z.val = Place.congrEquiv C₁.toRingEquiv C₁.commutes
            (placeOfPoint κ (algebraMap k κ r.val)) →
          (t z).val = Place.congrEquiv C₂.toRingEquiv C₂.commutes
            (placeOfPoint κ (algebraMap k κ (h r).val))) ∧
        ∀ (ζ : k) (_ : ζ ^ (n : ℕ) = 1) (r : {r : k // r ^ (n : ℕ) = b₁})
          (hr : (ζ * r.val) ^ (n : ℕ) = b₁),
          (h ⟨ζ * r.val, hr⟩).val = ζ ^ u * (h r).val := by
  intro v₁ v₂ t ht
  obtain ⟨e₁, he₁, hv₁⟩ := exists_cyclicCoverPlaceFiber_roots c₁ C₁ n (algebraMap k κ b₁) hC₁
  obtain ⟨e₂, he₂, hv₂⟩ := exists_cyclicCoverPlaceFiber_roots c₂ C₂ n (algebraMap k κ b₂) hC₂
  let hκ := (e₁.trans t).trans e₂.symm
  have hdeck := cyclicRootLabels_transport_of_deck (C₁ RatFunc.X) (C₂ RatFunc.X)
    e₁ e₂ hv₁ hv₂ d₁ d₂ hd₁ hd₂ μ u hu t ht
  obtain ⟨h, hh, hL⟩ := exists_cyclicRootLabelEquiv_of_geometric_deck
    k κ n b₁ b₂ a₁ a₂ hr₁ hr₂ u hκ hdeck
  refine ⟨h, ?_, hL⟩
  intro r z hz
  let rκ : {r : κ // r ^ (n : ℕ) = algebraMap k κ b₁} :=
    ⟨algebraMap k κ r.val, by rw [← map_pow, r.property]⟩
  have hz' : z = e₁ rκ := Subtype.ext (hz.trans (he₁ rκ).symm)
  have ht' : t (e₁ rκ) = e₂ (hκ rκ) := (e₂.apply_symm_apply _).symm
  rw [hz', ht', he₂, hh]

end AnabelianGeometry.KummerTheory
