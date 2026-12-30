module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.FixedNativeCyclicRecovery
public import Nyll.AnabelianGeometry.KummerTheory.SplitNativeCyclicLabelMatching

/-! # The recovery labels computed from the fixed native place family -/

public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField AnabelianGeometry.ProjectiveLine
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

private theorem cyclicNativeFiberMatching_eq_places
    {κ F₁ F₂ G₁ G₂ : Type} [Field κ] [Field F₁] [Field F₂] [Field G₁] [Field G₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ G₁] [Algebra κ G₂]
    [Algebra F₁ G₁] [Algebra F₂ G₂] [IsScalarTower κ F₁ G₁] [IsScalarTower κ F₂ G₂]
    [FiniteDimensional F₁ G₁] [FiniteDimensional F₂ G₂] [IsGalois F₁ G₁] [IsGalois F₂ G₂]
    {m u : ℕ} {z₁ : G₁} {z₂ : G₂}
    {v₁ v₁' : Place κ F₁} {v₂ v₂' : Place κ F₂}
    (hv₁ : v₁ = v₁') (hv₂ : v₂ = v₂')
    (N : CyclicNativeFiberMatching m u z₁ z₂ v₁ v₂) :
    ∃ M : CyclicNativeFiberMatching m u z₁ z₂ v₁' v₂',
      ∀ (w : Place.galoisPlaceFiber (L := G₁) v₁) (w' : Place.galoisPlaceFiber (L := G₁) v₁'),
        w'.val = w.val → (N.placeMatching w).val = (M.placeMatching w').val := by
  subst v₁'
  subst v₂'
  exact ⟨N, fun w w' h => congrArg (fun x => (N.placeMatching x).val) (Subtype.ext h.symm)⟩

/-- Assemble the actual native fiber family into the label object consumed
by cyclic Kummer recovery. Each finite output retains the initially fixed
place correspondence, even when the original base place is reparametrized. -/
theorem exists_fixedNativeCyclicLabels_of_placeFamily
    (k L κ : Type) [Field k] [Field L] [Field κ] [IsAlgClosed κ] [Algebra k L] [Algebra L κ]
    {F₁ F₂ G₁ G₂ : Type} [Field F₁] [Field F₂] [Field G₁] [Field G₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ G₁] [Algebra κ G₂]
    [Algebra F₁ G₁] [Algebra F₂ G₂] [IsScalarTower κ F₁ G₁] [IsScalarTower κ F₂ G₂]
    [FiniteDimensional F₁ G₁] [FiniteDimensional F₂ G₂] [IsGalois F₁ G₁] [IsGalois F₂ G₂]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c : s) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (p n : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) [HasEnoughRootsOfUnity L (p ^ n)]
    (c₁ : RatFunc κ ≃ₐ[κ] F₁) (c₂ : RatFunc κ ≃ₐ[κ] F₂)
    (C₁ : RatFunc κ ≃ₐ[κ] G₁) (C₂ : RatFunc κ ≃ₐ[κ] G₂)
    (S T : Finset (Projectivization L (L × L))) (E₁ E₂ : Finset L)
    (hInfS : (infinityPoint : Projectivization L (L × L)) ∈ S)
    (hInfT : (infinityPoint : Projectivization L (L × L)) ∈ T)
    (hS : ∀ r : L, affinePoint r ∈ S ↔ r ∈ E₁) (hT : ∀ r : L, affinePoint r ∈ T ↔ r ∈ E₂)
    (v₁ : s → Place κ F₁) (v₂ : s → Place κ F₂) :
    let m : ℕ+ := ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _⟩
    let u₀ := ((u : ℤ_[p]).toZModPow n).val
    let I := {d : s // d ≠ b}
    let f₁ : I → L := fun d => algebraMap k L (crossRatio a.val b.val c.val d.val.val)
    let f₂ : I → L := fun d => algebraMap k L
      (crossRatio (τ a).val (τ b).val (τ c).val (τ d.val).val)
    let V₁ : I → Place κ F₁ := fun d => Place.congrEquiv c₁.toRingEquiv c₁.commutes
      (placeOfPoint κ (algebraMap L κ (f₁ d)))
    let V₂ : I → Place κ F₂ := fun d => Place.congrEquiv c₂.toRingEquiv c₂.commutes
      (placeOfPoint κ (algebraMap L κ (f₂ d)))
    (∀ i : I, v₁ i.val = V₁ i) → (∀ i : I, v₂ i.val = V₂ i) →
    (∀ z, C₁.symm (algebraMap F₁ G₁ (c₁ z)) = ratFuncPowerHom κ m m.pos z) →
    (∀ z, C₂.symm (algebraMap F₂ G₂ (c₂ z)) = ratFuncPowerHom κ m m.pos z) →
    ∀ (_ : ∀ i (z : L), z ^ (p ^ n) = f₁ i → z ∈ E₁)
      (_ : ∀ i (z : L), z ^ (p ^ n) = f₂ i → z ∈ E₂)
      (_ : ∀ z : E₁, ∃ i, z.val ^ (p ^ n) = f₁ i)
      (_ : ∀ z : E₂, ∃ i, z.val ^ (p ^ n) = f₂ i)
      (r₁ r₂ : I → L) (_ : ∀ i, r₁ i ^ (p ^ n) = f₁ i) (_ : ∀ i, r₂ i ^ (p ^ n) = f₂ i)
      (N : ∀ d, CyclicNativeFiberMatching (p ^ n) u₀ (C₁ RatFunc.X) (C₂ RatFunc.X) (v₁ d) (v₂ d)),
      ∃ labels : FixedNativeCyclicLabels k L s t τ a b c p n u S T E₁ E₂,
        ∀ (i : I) (z : E₁), z.val ^ (p ^ n) = f₁ i →
          ∀ w : Place.galoisPlaceFiber (L := G₁) (v₁ i.val),
            w.val = Place.congrEquiv C₁.toRingEquiv C₁.commutes
              (placeOfPoint κ (algebraMap L κ z.val)) →
            ((N i.val).placeMatching w).val = Place.congrEquiv C₂.toRingEquiv C₂.commutes
              (placeOfPoint κ (algebraMap L κ (labels.matching z).val)) := by
  intro m u₀ I f₁ f₂ V₁ V₂ hv₁ hv₂ hC₁ hC₂ hmem₁ hmem₂ hroot₁ hroot₂ r₁ r₂ hr₁ hr₂ N
  let : HasEnoughRootsOfUnity L (m : ℕ) := by
    change HasEnoughRootsOfUnity L (p ^ n)
    infer_instance
  have h (i : I) := cyclicNativeFiberMatching_eq_places (hv₁ i) (hv₂ i) (N i.val)
  choose M hM using h
  obtain ⟨H, hE, hpow, hdeck, hcover, hplace, τY, infty, label, hiS, hiT, hsrc, htgt⟩ :=
    exists_splitNativeCyclicLabelMatching k L κ s t τ a b c hab hca hcb m u₀ c₁ c₂ C₁ C₂ hC₁ hC₂
      S T E₁ E₂ hInfS hInfT hS hT hmem₁ hmem₂ hroot₁ hroot₂ r₁ r₂ hr₁ hr₂ M
  refine ⟨⟨H, hE, hpow, hdeck, hcover, ⟨τY, infty, label, hiS, hiT, hsrc, htgt⟩⟩, ?_⟩
  intro i z hz w hw
  let w' : Place.galoisPlaceFiber (L := G₁) (V₁ i) := ⟨w.val, (hv₁ i) ▸ w.property⟩
  exact (hM i w w' rfl).trans (hplace i z.val hz w' hw)

end AnabelianGeometry.KummerTheory
