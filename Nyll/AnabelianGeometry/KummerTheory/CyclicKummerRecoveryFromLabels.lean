module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicKummerLabelNormalization
public import Nyll.AnabelianGeometry.KummerTheory.CyclicKummerProjectiveRecovery

/-! # Applying cyclic Kummer recovery to the original global cover labels -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual global cover correspondence can be used with its original
affine Kummer comparisons. Rescaling at the root one preserves all its base
powers and every one of the affine complement units. -/
theorem rationalConfiguration_schemeIso_of_cyclicKummerLabels
    (k L : Type) [Field k] [Field L] [CharZero L] [Infinite k] [Algebra k L]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c₀ : s) (hab : a ≠ b) (h₀a : c₀ ≠ a) (h₀b : c₀ ≠ b)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hm : 2 < p ^ n)
    (hfg : Field.FG L) [HasEnoughRootsOfUnity L (p ^ n)]
    (E₁ E₂ : Finset L) (hE : ∀ z : L, z ^ (p ^ n) = 1 → z ∈ E₁)
    (H : E₁ ≃ E₂) (u : ℤ_[p]ˣ) :
    let one : E₁ := ⟨1, hE 1 (one_pow _)⟩
    let h : E₁ ↪ L := ⟨fun x => (H x).val,
      fun _ _ hxy => H.injective (Subtype.ext hxy)⟩
    h one ^ (p ^ n) = 1 →
    (∀ z : E₁, z.val ^ (p ^ n) = 1 →
      h z = z.val ^ (PadicInt.toZModPow n (u : ℤ_[p])).val * h one) →
    (∀ (x z : E₁) (_ : z.val ^ (p ^ n) = 1)
      (hxz : x.val ≠ z.val) (hz0 : z.val ≠ 0) (hhz0 : h z ≠ 0) (hhxz : h x ≠ h z)
      (j : ℕ),
      finitePowerClass (p ^ j) (affineComplementUnit (h x) (h z) hhz0 hhxz) =
        finitePowerClass (p ^ j) (affineComplementUnit x.val z.val hz0 hxz) ^
          ((PadicInt.toZModPow j (u : ℤ_[p])).val : ℤ)) →
    (∀ c : s, c ≠ b → ∃ x : E₁,
      x.val ^ (p ^ n) = algebraMap k L (crossRatio a.val b.val c₀.val c.val) ∧
      h x ^ (p ^ n) = algebraMap k L
        (crossRatio (τ a).val (τ b).val (τ c₀).val (τ c).val)) →
    let f := matchTriplesLinearEquiv a.val b.val c₀.val (τ a).val (τ b).val (τ c₀).val
      (Subtype.val_injective.ne hab) (Subtype.val_injective.ne h₀b)
      (Subtype.val_injective.ne h₀a) (Subtype.val_injective.ne (τ.injective.ne hab))
      (Subtype.val_injective.ne (τ.injective.ne h₀b))
      (Subtype.val_injective.ne (τ.injective.ne h₀a))
    u = 1 ∧ (∀ c : s, projectiveLinearEquiv f c.val = (τ c).val) ∧
      ∃ I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme),
        I.hom ≫ (rationalConfigurationOpen t).ι =
          (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso f).hom ∧
        I.hom ≫ ((rationalConfigurationOpen t).ι ≫ π k 1) =
          (rationalConfigurationOpen s).ι ≫ π k 1 := by
  intro one h hpow hdeck hclass hcover f
  have hn : (p ^ n : ℕ) ≠ 0 := (lt_trans (by decide : 0 < 2) hm).ne'
  have hne : h one ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hn] at hpow
    exact zero_ne_one hpow
  let g := normalizeCyclicCuspLabels h one hne
  apply rationalConfiguration_schemeIso_of_cyclicKummer k L s t τ a b c₀ hab h₀a h₀b
    p n hm hfg E₁ hE g u
  · intro z hz
    exact normalizeCyclicCuspLabels_of_deck_action h one hne _ z (hdeck z hz)
  · intro x z hz hxz hz0 hgz0 hgxz j
    have hhz0 : h z ≠ 0 := by
      intro hz'
      apply hgz0
      change h z / h one = 0
      rw [hz', zero_div]
    have hhxz : h x ≠ h z := h.injective.ne (fun he => hxz (congrArg Subtype.val he))
    have he := normalizeCyclicCuspLabels_affineComplementUnit_eq
      h one hne x z hhz0 hhxz hgz0 hgxz
    exact (congrArg (finitePowerClass (p ^ j)) he).trans
      (hclass x z hz hxz hz0 hhz0 hhxz j)
  · intro x hx
    obtain ⟨z, hz₁, hz₂⟩ := hcover x hx
    exact ⟨z, hz₁, (normalizeCyclicCuspLabels_pow h one hne _ hpow z).trans hz₂⟩

end AnabelianGeometry.KummerTheory
