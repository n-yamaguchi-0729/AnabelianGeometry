module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverProjectiveLabels
public import Nyll.AnabelianGeometry.KummerTheory.CyclicKummerLabelNormalization
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicKummerRecovery

/-! # Projective recovery using the original global cyclic boundary labels -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.propDecidable MvPolynomial.gradedAlgebra Polynomial.algebra
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Identify the native projective cusp bijection with the original global
finite label bijection, including their common point at infinity. -/
structure CyclicRecoveryProjectiveLabels
    {L : Type} [Field L] (S T : Finset (Projectivization L (L × L)))
    {E₁ E₂ : Finset L} (H : E₁ ≃ E₂) where
  /-- The actual projective cusp matching used by the marked group transport. -/
  matching : S ≃ T
  /-- The source cusp at infinity. -/
  infinity : S
  /-- Realize an original finite source label by its actual projective cusp. -/
  finiteLabel : E₁ → S
  /-- The original source infinite cusp has the standard projective label. -/
  sourceInfinity : infinity.val = infinityPoint
  /-- The matched target infinite cusp has the same standard label. -/
  targetInfinity : (matching infinity).val = infinityPoint
  /-- The finite labels retain their literal source affine coordinates. -/
  sourceAffine : ∀ x, (finiteLabel x).val = affinePoint x.val
  /-- The same matching retains the original target affine coordinates. -/
  targetAffine : ∀ x, (matching (finiteLabel x)).val = affinePoint (H x).val

/-- The original finite and infinite projective boundary memberships supply
the exact input for marked projective recovery. -/
theorem exists_cyclicRecoveryProjectiveLabels
    {L : Type} [Field L] (S T : Finset (Projectivization L (L × L)))
    (E₁ E₂ : Finset L) (H : E₁ ≃ E₂)
    (hInfS : (infinityPoint : Projectivization L (L × L)) ∈ S)
    (hInfT : (infinityPoint : Projectivization L (L × L)) ∈ T)
    (hS : ∀ r : L, affinePoint r ∈ S ↔ r ∈ E₁)
    (hT : ∀ r : L, affinePoint r ∈ T ↔ r ∈ E₂) :
    Nonempty (CyclicRecoveryProjectiveLabels S T H) := by
  obtain ⟨τ, i, label, hiS, hiT, hsrc, htgt⟩ :=
    exists_cyclicCover_projectiveLabelMatching S T E₁ E₂ hInfS hInfT hS hT H
  exact ⟨⟨τ, i, label, hiS, hiT, hsrc, htgt⟩⟩

private theorem nativeCyclic_crossRatio_first
    {K : Type} [Field K] (a b c : Projectivization K (K × K)) : crossRatio a b c a = 0 := by
  have h : bracket a.rep a.rep = 0 := by
    change a.rep.1 * a.rep.2 - a.rep.2 * a.rep.1 = 0
    rw [mul_comm a.rep.2 a.rep.1, sub_self]
  change homogeneousCrossRatio a.rep b.rep c.rep a.rep = 0
  simp only [homogeneousCrossRatio, h, zero_mul, zero_div]

/-- The original global finite label equivalence, its deck action, and the
compatible native marked first quotient determine the actual projective
recovery. The same boundary matching supplies the cusp decomposition data. -/
theorem rationalConfiguration_schemeIso_of_nativeCyclicKummer
    (k L κ : Type) [Field k] [Infinite k] [Field L] [CharZero L] [Algebra k L]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra L κ] [IsAlgClosure L κ]
    (s t : Finset (Projectivization k (k × k))) (τ : s ≃ t)
    (a b c₀ : s) (hab : a ≠ b) (h₀a : c₀ ≠ a) (h₀b : c₀ ≠ b)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hm : 2 < p ^ n)
    (hfg : Field.FG L) [HasEnoughRootsOfUnity L (p ^ n)]
    (E₁ E₂ : Finset L) (hE : ∀ z : L, z ^ (p ^ n) = 1 → z ∈ E₁)
    (H : E₁ ≃ E₂) (u : ℤ_[p]ˣ)
    (hpow : (H ⟨1, hE 1 (one_pow _)⟩).val ^ (p ^ n) = 1)
    (hdeck : ∀ z : E₁, z.val ^ (p ^ n) = 1 → (H z).val =
      z.val ^ (PadicInt.toZModPow n (u : ℤ_[p])).val * (H ⟨1, hE 1 (one_pow _)⟩).val)
    (hcover : ∀ c : s, c ≠ b → ∃ x : E₁,
      x.val ^ (p ^ n) = algebraMap k L (crossRatio a.val b.val c₀.val c.val) ∧
      (H x).val ^ (p ^ n) = algebraMap k L
        (crossRatio (τ a).val (τ b).val (τ c₀).val (τ c).val))
    (S T : Finset (Projectivization L (L × L))) (labels : CyclicRecoveryProjectiveLabels S T H)
    (Ω : Type) [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit)) :
    let : Field.FG L := hfg
    let : Algebra (originalFieldGeometricScheme L κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra L κ S Ω
    let : Algebra (originalFieldGeometricScheme L κ T).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra L κ T Ω
    let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
    let : IsAlgClosure (originalFieldGeometricScheme L κ S).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure L κ S Ω
    let : IsAlgClosure (originalFieldGeometricScheme L κ T).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure L κ T Ω
    let τY := labels.matching
    let εS := rationalConfigurationBoundaryPlaceEquiv L κ S
    let εT := rationalConfigurationBoundaryPlaceEquiv L κ T
    let τB := εS.symm.trans (τY.trans εT)
    ∀ (β : rationalConfigurationArithmeticProPAbelianGroup L κ S Ω p ≃ₜ*
          rationalConfigurationArithmeticProPAbelianGroup L κ T Ω p)
      (hβ : ∀ g, rationalConfigurationArithmeticProPAbelianProjection L κ T Ω p (β g) =
        rationalConfigurationArithmeticProPAbelianProjection L κ S Ω p g),
      CyclicFirstBoundaryMarking L κ S T τY τB Ω Ω p β hβ e (u : ℤ_[p]) →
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
  intro fgL aS aT closedΩ cloS cloT τY εS εT τB β hβ marking f
  have hτB (v : S) : τB (rationalConfigurationBoundaryPlace L κ S v) =
      rationalConfigurationBoundaryPlace L κ T (τY v) := by
    change εT (τY (εS.symm (εS v))) = εT (τY v)
    rw [εS.symm_apply_apply]
  let one : E₁ := ⟨1, hE 1 (one_pow _)⟩
  let raw : E₁ ↪ L := ⟨fun x => (H x).val, fun _ _ h => H.injective (Subtype.ext h)⟩
  have hone : raw one ≠ 0 := by
    intro heq
    have h := hpow
    change raw one ^ (p ^ n) = 1 at h
    rw [heq, zero_pow (lt_trans (by decide : 0 < 2) hm).ne'] at h
    exact zero_ne_one h
  let targetScale := Units.mk0 (raw one) hone
  let h := normalizeCyclicCuspLabels raw one hone
  have hroot (z : E₁) (hz : z.val ^ (p ^ n) = 1) :
      h z = z.val ^ (PadicInt.toZModPow n (u : ℤ_[p])).val :=
    normalizeCyclicCuspLabels_of_deck_action raw one hone _ z (hdeck z hz)
  have hpowBase (c : s) (hcb : c ≠ b) : ∃ x : E₁,
      x.val ^ (p ^ n) = algebraMap k L (crossRatio a.val b.val c₀.val c.val) ∧
      h x ^ (p ^ n) = algebraMap k L
        (crossRatio (τ a).val (τ b).val (τ c₀).val (τ c).val) := by
    obtain ⟨x, hx, htx⟩ := hcover c hcb
    exact ⟨x, hx, (normalizeCyclicCuspLabels_pow raw one hone _ hpow x).trans htx⟩
  obtain ⟨z₀, hz₀, htz₀⟩ := hcover a hab
  have hzero : z₀.val = 0 := eq_zero_of_pow_eq_zero
    (hz₀.trans (by rw [nativeCyclic_crossRatio_first, map_zero]))
  have htzero : (H z₀).val = 0 := eq_zero_of_pow_eq_zero
    (htz₀.trans (by rw [nativeCyclic_crossRatio_first, map_zero]))
  let label := labels.finiteLabel
  let o := label z₀
  let i := labels.infinity
  have hsrc (x : E₁) :=
    cyclicLabel_rep_of_affinePoint (label x).val x.val (labels.sourceAffine x)
  have htgt (x : E₁) :=
    cyclicLabel_rep_of_affinePoint (τY (label x)).val (H x).val (labels.targetAffine x)
  have hcoord₂ (x : E₁) : (τY (label x)).val.rep.1 / (τY (label x)).val.rep.2 =
      (targetScale : L) * h x :=
    (htgt x).2.trans (mul_div_cancel₀ (raw x) hone).symm
  exact rationalConfiguration_schemeIso_of_marked_cyclicKummer k L κ s t τ a b c₀
    hab h₀a h₀b p n hm hfg E₁ hE h u hroot hpowBase S T τY o i
    (hsrc z₀).1 ((hsrc z₀).2.trans hzero)
    (cyclicLabel_rep_of_infinityPoint i.val labels.sourceInfinity)
    (htgt z₀).1 ((htgt z₀).2.trans htzero)
    (cyclicLabel_rep_of_infinityPoint (τY i).val labels.targetInfinity)
    label (fun x => (hsrc x).1) (fun x => (hsrc x).2) (fun x => (htgt x).1)
    targetScale hcoord₂ Ω e β hβ τB hτB marking

end AnabelianGeometry.KummerTheory
