/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.RationalConfigurationMatchIso
public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerFiniteComparison

/-! # Recovering the actual split rational curve from the cyclic cover labels

The cover's finite Kummer comparisons determine the continuous classes.
Cyclotomic rigidity fixes the cover labels, and taking their original powers
then shows that the prescribed matching projective map carries every cusp.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The cover matching, normalized above 1, forces the same normalized
projective coordinate on every base cusp and realizes the prescribed labels
by an actual isomorphism of the two open curves. -/
theorem rationalConfiguration_schemeIso_of_cyclicKummer
    (k L : Type) [Field k] [Field L] [CharZero L] [Infinite k] [Algebra k L]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c₀ : s) (hab : a ≠ b) (h₀a : c₀ ≠ a) (h₀b : c₀ ≠ b)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hm : 2 < p ^ n)
    (hfg : Field.FG L) [HasEnoughRootsOfUnity L (p ^ n)]
    (E : Finset L) (hE : ∀ z : L, z ^ (p ^ n) = 1 → z ∈ E)
    (h : E ↪ L) (u : ℤ_[p]ˣ)
    (hroot : ∀ z : E, z.val ^ (p ^ n) = 1 →
      h z = z.val ^ (PadicInt.toZModPow n (u : ℤ_[p])).val)
    (hclass : ∀ (x z : E) (_ : z.val ^ (p ^ n) = 1)
      (hxz : x.val ≠ z.val) (hz0 : z.val ≠ 0) (hhz0 : h z ≠ 0) (hhxz : h x ≠ h z)
      (j : ℕ),
      finitePowerClass (p ^ j) (affineComplementUnit (h x) (h z) hhz0 hhxz) =
        finitePowerClass (p ^ j) (affineComplementUnit x.val z.val hz0 hxz) ^
          ((PadicInt.toZModPow j (u : ℤ_[p])).val : ℤ))
    (hcover : ∀ c : s, c ≠ b → ∃ x : E,
      x.val ^ (p ^ n) = algebraMap k L (crossRatio a.val b.val c₀.val c.val) ∧
      h x ^ (p ^ n) = algebraMap k L
        (crossRatio (τ a).val (τ b).val (τ c₀).val (τ c).val)) :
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
  intro f
  have hclasses (x z : E) (hz : z.val ^ (p ^ n) = 1)
      (hxz : x.val ≠ z.val) (hz0 : z.val ≠ 0) (hhz0 : h z ≠ 0) (hhxz : h x ≠ h z) :
      adicKummerClass p L (affineComplementUnit (h x) (h z) hhz0 hhxz) =
        (u : ℤ_[p]) • adicKummerClass p L (affineComplementUnit x.val z.val hz0 hxz) :=
    adicKummerClass_eq_smul_of_finitePowerClasses p L _ _ (u : ℤ_[p])
      (fun j => by
        simpa only [zpow_natCast] using hclass x z hz hxz hz0 hhz0 hhxz j)
  obtain ⟨hu, hfix⟩ := eq_one_and_embedding_eq_val_of_adicKummerClass
    p L hfg n hm E hE h u hroot hclasses
  refine ⟨hu, AnabelianGeometry.WeightFiltration.rationalConfiguration_schemeIso_of_matchTriples
    k s t τ a b c₀ hab h₀a h₀b ?_⟩
  intro c
  by_cases hcb : c = b
  · subst c
    exact matchTriples_second _ _ _ _ _ _ _ _ _ _ _ _
  have hratio : crossRatio a.val b.val c₀.val c.val =
      crossRatio (τ a).val (τ b).val (τ c₀).val (τ c).val := by
    obtain ⟨x, hxs, hxt⟩ := hcover c hcb
    apply (algebraMap k L).injective
    rw [← hxs, ← hxt, hfix x]
  exact matchTriples_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Subtype.val_injective.ne hcb) (Subtype.val_injective.ne (τ.injective.ne hcb)) hratio

end AnabelianGeometry.KummerTheory
